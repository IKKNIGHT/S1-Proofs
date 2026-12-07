#!/usr/bin/env python3
"""Is it still open?  Check whether a small open problem has already been settled.

Given problem IDs such as ``"WOWII 358"``, ``"Erdos 647"`` or ``A262824``, this script
searches the places where 2026-era solutions usually show up and prints a dated
status card per problem:

* GitHub code search (several spellings of the ID), with every hit re-checked locally,
  classified by the words around the ID (counterexample / proof / partial / mention),
  and dated by the commits that mention the ID
* google-deepmind/formal-conjectures (Lean statements with ``@[category research open|solved]``)
* teorth/erdosproblems ``data/problems.yaml`` (Erdős problems only)
* arXiv (export API), Zenodo (records API) and the OEIS entry (OEIS IDs only)

Sources that cannot be reached are reported as such; they never count as "nothing found".
The verdict is a heuristic: always open the links before trusting it.

Usage::

    python3 tools/still_open/still_open.py "WOWII 358" "Erdos 647" A262824
    python3 tools/still_open/still_open.py --json "Graffiti 84" > card.json

Only the Python standard library is needed.  GitHub calls go through ``gh api`` when the
GitHub CLI is installed and signed in, otherwise through ``GITHUB_TOKEN``/``GH_TOKEN``.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field, asdict

USER_AGENT = "still-open-checker/1.0 (+https://github.com/IKKNIGHT/S1-Proofs)"
DEFAULT_EXCLUDE = ["IKKNIGHT/S1-Proofs"]
FC_RAW = "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures"
ERDOS_YAML = "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml"

# --------------------------------------------------------------------------------------
# Problem IDs
# --------------------------------------------------------------------------------------


@dataclass
class Problem:
    family: str  # "wowii" | "erdos" | "oeis" | "text"
    number: str  # "358", "647", "A262824", or free text
    label: str

    @property
    def n(self) -> int | None:
        return int(self.number) if self.number.isdigit() else None


_WOWII_WORDS = r"(?:wowii|wow\s*ii|graffiti(?:\.pc)?|written\s+on\s+the\s+wall(?:\s+ii)?)"
_ERDOS_WORDS = r"(?:erd(?:o|ő|ö|\\H\{o\}|\\\"o)s(?:\s+problems?)?)"


def parse_problem(text: str) -> Problem:
    t = text.strip()
    m = re.fullmatch(r"(?i)(?:oeis\s*)?A?0*(\d{1,6})", t)
    if m and (t.upper().startswith("A") or t.lower().startswith("oeis")):
        return Problem("oeis", f"A{int(m.group(1)):06d}", f"OEIS A{int(m.group(1)):06d}")
    m = re.fullmatch(rf"(?i){_WOWII_WORDS}[\s#:_\-]*(?:conj(?:ecture)?\.?\s*)?(?:no\.?\s*)?(\d+)", t)
    if m:
        return Problem("wowii", str(int(m.group(1))), f"WOWII {int(m.group(1))}")
    m = re.fullmatch(rf"(?i){_ERDOS_WORDS}[\s#:_\-]*(?:no\.?\s*)?(\d+)", t)
    if m:
        return Problem("erdos", str(int(m.group(1))), f"Erdős {int(m.group(1))}")
    return Problem("text", t, t)


def github_queries(p: Problem) -> list[str]:
    """Code-search queries; each hit is re-checked with `mentions()` afterwards."""
    n = p.number
    if p.family == "wowii":
        return [f'"WOWII {n}"', f"wowii{n}", f"graffiti{n}", f'"Graffiti {n}"',
                f'"Graffiti.pc" {n}', f"GraphConjecture{n}"]
    if p.family == "erdos":
        return [f'"Erdos problem {n}"', f'"Erdős problem {n}"', f"erdos_{n}", f"erdos{n}",
                f'"erdosproblems.com/{n}"']
    if p.family == "oeis":
        return [p.number]
    return [f'"{p.number}"']


def id_regex(p: Problem) -> re.Pattern:
    n = re.escape(p.number)
    sep = r"[\s_\-\.:#/]*"
    if p.family == "wowii":
        return re.compile(
            rf"(?i)(?:{_WOWII_WORDS}|graph_?conjecture){sep}(?:conj(?:ecture)?\.?{sep})?(?:no\.?{sep})?0*{n}(?!\d)")
    if p.family == "erdos":
        return re.compile(
            rf"(?i)(?:{_ERDOS_WORDS}|erdosproblems\.com){sep}(?:problem{sep})?(?:no\.?{sep})?0*{n}(?!\d)")
    if p.family == "oeis":
        return re.compile(rf"(?<![A-Za-z0-9])A0*{int(p.number[1:])}(?!\d)")
    return re.compile(re.escape(p.number), re.I)


# A weaker match used only when the file as a whole is clearly about the right family,
# e.g. a WOWII write-up that later says "Conjecture 358".
def loose_regex(p: Problem) -> re.Pattern | None:
    if p.family in ("wowii", "erdos"):
        return re.compile(rf"(?i)(?:conjecture|problem|conj\.)[\s_\-#:]*(?:no\.?\s*)?0*{re.escape(p.number)}(?!\d)")
    return None


def family_regex(p: Problem) -> re.Pattern | None:
    if p.family == "wowii":
        return re.compile(rf"(?i){_WOWII_WORDS}")
    if p.family == "erdos":
        return re.compile(rf"(?i){_ERDOS_WORDS}|erdosproblems")
    return None


MATH_CONTEXT = re.compile(r"(?i)conjecture|theorem|lemma|proof|counter-?example|vert(?:ex|ices)|inequality"
                          r"|sequence|oeis|integer|graph")


def mentions(p: Problem, path: str, text: str) -> list[int]:
    """Offsets in `path + "\\n" + text` where the problem is mentioned (math files only)."""
    blob = path + "\n" + text
    if not MATH_CONTEXT.search(blob):
        return []  # e.g. an ML label file that happens to contain "graffiti 358"
    hits = [m.start() for m in id_regex(p).finditer(blob)]
    if not hits:
        lr, fr = loose_regex(p), family_regex(p)
        if lr and fr and fr.search(blob):
            hits = [m.start() for m in lr.finditer(blob)]
    return hits


# --------------------------------------------------------------------------------------
# Classifying what a file says about the problem
# --------------------------------------------------------------------------------------

DISPROOF = re.compile(r"(?i)(?<!no )(?<!no small )(?<!without a )counter-?examples?\b(?! search)|(?<!or )(?<!or-)(?<!or_)\bdisprov\w*|\brefut\w*"
                      r"|\bis false\b|\bconjecture fails\b|\bdoes not hold\b")
PROOF = re.compile(r"(?i)(?<!not a )(?<!no )(?<!without )(?<!not )\bwe prove\b|\bproved\b|\bproven\b|(?<!not a )(?<!no )\bproof of\b|\bis true\b|\bholds for all\b"
                   r"|\bresolved\b|\bsettled\b|\bsolved\b|\bQ\.?E\.?D\b|\bverified in lean\b")
PARTIAL = re.compile(r"(?i)\bno counter-?examples?\b|\bpartial\b|\bspecial case\b|\bup to n\b|\bfor n ?(?:≤|<=)"
                     r"|\bwork in progress\b|\bconjecturally\b|\bverified (?:up to|for)\b|\bn\s*(?:≤|<=|<)\s*\d"
                     r"|\breduction\b|\bsub-?goal\b|\bstep\b|\bnot a proof\b|\bcomputational evidence\b")
SAYS_OPEN = re.compile(r"(?i)\b(?:remains|still|is|stays|status:?)\s+`?open\b|\bopen problem\b|\bunsolved\b|\bunresolved\b"
                       r"|\bnot (?:a claim that|claimed to be) (?:the problem is )?(?:solved|resolved)")
LEAN_DECL = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:(\[{]+)")
SORRY = re.compile(r"\bsorry\b|\badmit\b")
TIGHT = 250  # a claim word must sit this close to a mention of the ID to count as a claim about it


@dataclass
class FileHit:
    repo: str
    path: str
    url: str
    kinds: list[str]
    snippet: str
    lean: str = ""  # "", "sorry-free", "has sorry"
    lean_theorem: str = ""  # sorry-free theorem whose name names the problem


def lean_name_matches(p: Problem, name: str) -> bool:
    """True for names like `conjecture169`, `graphConjecture84`, `erdos_647`, `Graffiti169.foo`, `OeisA262824.main`;
    False for auxiliary lemmas that merely mention the number (`dvd_of_isErdos647Solution`)."""
    num = str(int(p.number[1:])) if p.family == "oeis" else p.number
    return re.search(rf"(?:^|\.)[A-Za-z]*_?0*{re.escape(num)}(?:[_.]|$)", name) is not None


def classify(p: Problem, path: str, text: str) -> tuple[list[str], str, str, str]:
    """Return (kinds, snippet, lean_status, lean_theorem) for one file that mentions the problem.

    kinds: "disproof"/"proof" (claim word within TIGHT chars of the ID), "open" (says it is still open),
    "partial" (bounded search, special case), "mention" (none of these).
    """
    blob = path + "\n" + text
    offs = mentions(p, path, text)[:30]
    tight = [blob[max(0, o - TIGHT): o + TIGHT] for o in offs]
    kinds = []
    if any(DISPROOF.search(w) for w in tight):
        kinds.append("disproof")
    if any(PROOF.search(w) for w in tight):
        kinds.append("proof")
    if any(SAYS_OPEN.search(w) for w in tight):
        kinds.append("open")
    if any(PARTIAL.search(w) for w in tight):
        kinds.append("partial")
    lean, lean_thm = "", ""
    if path.endswith(".lean"):
        body = _strip_lean_comments(text)
        names = LEAN_DECL.findall(body)
        if names:
            lean = "has sorry" if SORRY.search(body) else "sorry-free"
            if lean == "sorry-free":
                named = [nm for nm in names if lean_name_matches(p, nm)]
                if named:
                    lean_thm = named[-1]
                    if "proof" not in kinds and "disproof" not in kinds:
                        kinds.insert(0, "proof")
    if not kinds:
        kinds.append("mention")
    snippet = ""
    for rx in (DISPROOF, PROOF, SAYS_OPEN, PARTIAL):
        for w in tight:
            m = rx.search(w)
            if m:
                snippet = _one_line(w[max(0, m.start() - 110): m.end() + 110])
                break
        if snippet:
            break
    if not snippet and tight:
        snippet = _one_line(tight[0][TIGHT - 60: TIGHT + 160])
    return kinds, snippet, lean, lean_thm


def _strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def _one_line(s: str, limit: int = 220) -> str:
    s = re.sub(r"\s+", " ", s).strip()
    return s if len(s) <= limit else s[: limit - 1] + "…"


# --------------------------------------------------------------------------------------
# HTTP + GitHub transport (with a small on-disk cache and rate-limit handling)
# --------------------------------------------------------------------------------------


class Net:
    def __init__(self, cache_dir: str | None, ttl_hours: float, verbose: bool):
        self.cache_dir = cache_dir
        self.ttl = ttl_hours * 3600
        self.verbose = verbose
        self.use_gh = shutil.which("gh") is not None and subprocess.run(
            ["gh", "auth", "token"], capture_output=True).returncode == 0
        self.token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)

    def log(self, msg: str):
        if self.verbose:
            print(f"[still-open] {msg}", file=sys.stderr)

    # -- cache --
    def _cache(self, key: str):
        if not self.cache_dir:
            return None
        f = os.path.join(self.cache_dir, hashlib.sha256(key.encode()).hexdigest() + ".json")
        if os.path.exists(f) and time.time() - os.path.getmtime(f) < self.ttl:
            with open(f) as fh:
                return json.load(fh)
        return None

    def _store(self, key: str, value):
        if self.cache_dir:
            f = os.path.join(self.cache_dir, hashlib.sha256(key.encode()).hexdigest() + ".json")
            with open(f, "w") as fh:
                json.dump(value, fh)

    # -- plain HTTP --
    def get_text(self, url: str, timeout: float = 30) -> tuple[int, str]:
        """Return (status, body). status 0 means unreachable."""
        cached = self._cache("GET " + url)
        if cached is not None:
            return cached[0], cached[1]
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                out = (r.status, r.read().decode("utf-8", "replace"))
        except urllib.error.HTTPError as e:
            out = (e.code, "")
        except Exception as e:  # network refused, DNS, TLS, timeout
            self.log(f"unreachable {url}: {e}")
            return 0, ""
        if out[0] in (200, 404):
            self._store("GET " + url, list(out))
        return out

    # -- GitHub REST --
    def gh(self, path: str, params: dict[str, str], accept: str | None = None) -> dict | None:
        key = "GH " + path + json.dumps(params, sort_keys=True) + (accept or "")
        cached = self._cache(key)
        if cached is not None:
            return cached
        for attempt in range(4):
            status, headers, body = self._gh_once(path, params, accept)
            if status == 200:
                data = json.loads(body)
                self._store(key, data)
                return data
            if status in (403, 429) and headers.get("x-ratelimit-remaining") == "0":
                wait = max(1, int(headers.get("x-ratelimit-reset", "0")) - int(time.time())) + 1
                wait = min(wait, 70)
                self.log(f"GitHub rate limit ({headers.get('x-ratelimit-resource')}); waiting {wait}s")
                time.sleep(wait)
                continue
            if status in (403, 429) and "retry-after" in headers:
                time.sleep(min(70, int(headers["retry-after"])))
                continue
            if status >= 500 or status == 0:
                time.sleep(2 ** attempt)
                continue
            self.log(f"GitHub {path} {params} -> HTTP {status}: {body[:200]}")
            return None
        return None

    def _gh_once(self, path, params, accept):
        if self.use_gh:
            cmd = ["gh", "api", "-i", "-X", "GET", path]
            for k, v in params.items():
                cmd += ["-f", f"{k}={v}"]
            if accept:
                cmd += ["-H", f"Accept: {accept}"]
            r = subprocess.run(cmd, capture_output=True, text=True)
            raw = r.stdout
            head, _, body = raw.partition("\r\n\r\n")
            if not body:
                head, _, body = raw.partition("\n\n")
            lines = head.splitlines()
            m = re.match(r"HTTP/\S+\s+(\d+)", lines[0]) if lines else None
            status = int(m.group(1)) if m else 0
            headers = {}
            for ln in lines[1:]:
                k, _, v = ln.partition(":")
                headers[k.strip().lower()] = v.strip()
            return status, headers, body
        url = "https://api.github.com/" + path.lstrip("/") + "?" + urllib.parse.urlencode(params)
        h = {"User-Agent": USER_AGENT, "Accept": accept or "application/vnd.github+json"}
        if self.token:
            h["Authorization"] = f"Bearer {self.token}"
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=30) as r:
                return r.status, {k.lower(): v for k, v in r.headers.items()}, r.read().decode()
        except urllib.error.HTTPError as e:
            return e.code, {k.lower(): v for k, v in e.headers.items()}, e.read().decode("utf-8", "replace")
        except Exception:
            return 0, {}, ""


# --------------------------------------------------------------------------------------
# Sources
# --------------------------------------------------------------------------------------


@dataclass
class SourceResult:
    name: str
    reachable: bool
    summary: str
    signal: str = "none"  # "solved" | "attempt" | "open" | "none"
    links: list[str] = field(default_factory=list)
    date: str = ""


@dataclass
class RepoFinding:
    repo: str
    kinds: list[str]
    files: list[FileHit]
    first_commit: str = ""
    last_commit: str = ""
    created: str = ""
    pushed: str = ""
    description: str = ""


def search_github(net: Net, p: Problem, exclude: list[str], max_files: int) -> tuple[SourceResult, list[RepoFinding]]:
    items: dict[str, dict] = {}
    any_ok = False
    for q in github_queries(p):
        data = net.gh("search/code", {"q": q, "per_page": "50"})
        if data is None:
            continue
        any_ok = True
        for it in data.get("items", []):
            items.setdefault(it["html_url"], it)
    if not any_ok:
        return SourceResult("GitHub code search", False, "unreachable or not signed in"), []
    excl = {e.lower() for e in exclude}
    by_repo: dict[str, list[FileHit]] = {}
    checked = 0
    for url, it in items.items():
        repo = it["repository"]["full_name"]
        if repo.lower() in excl or checked >= max_files:
            continue
        sha = urllib.parse.parse_qs(urllib.parse.urlparse(it["url"]).query).get("ref", ["HEAD"])[0]
        status, text = net.get_text(f"https://raw.githubusercontent.com/{repo}/{sha}/{urllib.parse.quote(it['path'])}")
        checked += 1
        if status != 200 or not mentions(p, it["path"], text[:400_000]):
            continue
        kinds, snippet, lean, thm = classify(p, it["path"], text[:400_000])
        by_repo.setdefault(repo, []).append(FileHit(repo, it["path"], url, kinds, snippet, lean, thm))
    findings = []
    for repo, files in by_repo.items():
        kinds = sorted({k for f in files for k in f.kinds}, key=KIND_ORDER.index)
        findings.append(RepoFinding(repo, kinds, files))
    findings.sort(key=lambda r: (KIND_ORDER.index(r.kinds[0]), -len(r.files)))
    for rf in findings[:8]:
        date_repo(net, p, rf)
    n_claims = sum(1 for r in findings if {"proof", "disproof"} & set(r.kinds))
    summary = (f"{len(items)} raw hits, {sum(len(r.files) for r in findings)} files in {len(findings)} repos "
               f"really mention it ({n_claims} with proof/disproof language)")
    signal = "solved" if n_claims else ("attempt" if findings else "none")
    return SourceResult("GitHub code search", True, summary, signal), findings


KIND_ORDER = ["disproof", "proof", "open", "partial", "mention"]


def date_repo(net: Net, p: Problem, rf: RepoFinding):
    term = p.number if p.family != "text" else f'"{p.number}"'
    for order, attr in (("asc", "first_commit"), ("desc", "last_commit")):
        data = net.gh("search/commits", {"q": f"repo:{rf.repo} {term}", "sort": "committer-date",
                                         "order": order, "per_page": "1"})
        if data and data.get("items"):
            setattr(rf, attr, data["items"][0]["commit"]["committer"]["date"][:10])
    data = net.gh("search/repositories", {"q": f"repo:{rf.repo}"})
    if data and data.get("items"):
        r = data["items"][0]
        rf.created, rf.pushed = r["created_at"][:10], r["pushed_at"][:10]
        rf.description = r.get("description") or ""


def fc_paths(p: Problem) -> list[str]:
    if p.family == "wowii":
        return [f"WrittenOnTheWallII/GraphConjecture{p.number}.lean", f"WrittenOnTheWallII/{p.number}.lean"]
    if p.family == "erdos":
        return [f"ErdosProblems/{p.number}.lean"]
    if p.family == "oeis":
        return [f"OEIS/{int(p.number[1:])}.lean"]
    return []


FC_CATEGORY = re.compile(r"@\[category\s+(research\s+(?:open|solved|formally\s+solved[^,\]]*)|[a-z ]+?)\s*[,\]]")


def parse_fc_categories(text: str) -> list[tuple[str, str]]:
    """[(category, theorem name)] for every `@[category ...]` theorem in a formal-conjectures file."""
    out = []
    for m in FC_CATEGORY.finditer(text):
        cat = re.sub(r"\s+", " ", m.group(1)).strip()
        t = re.search(r"(?:theorem|lemma)\s+(\S+)", text[m.end(): m.end() + 600])
        out.append((cat, t.group(1) if t else "?"))
    return out


def check_formal_conjectures(net: Net, p: Problem) -> SourceResult:
    name = "formal-conjectures"
    paths = fc_paths(p)
    if not paths:
        return SourceResult(name, True, "no file layout known for free-text IDs")
    for rel in paths:
        status, text = net.get_text(f"{FC_RAW}/{rel}")
        if status == 0:
            return SourceResult(name, False, "raw.githubusercontent.com unreachable")
        if status == 200:
            cats = [(c, t) for c, t in parse_fc_categories(text) if c.startswith("research")]
            link = f"https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/{rel}"
            if not cats:
                return SourceResult(name, True, "statement file exists, no research tags", "none", [link])
            main = cats[0]
            solved = [t for c, t in cats if "solved" in c]
            summary = f"main `{main[1]}` tagged **{main[0]}**"
            if len(cats) > 1:
                summary += f"; {len(solved)}/{len(cats)} research statements tagged solved"
            sig = "solved" if "solved" in main[0] else "open"
            return SourceResult(name, True, summary, sig, [link])
    return SourceResult(name, True, "no Lean statement found", "none")


ERDOS_SOLVED = re.compile(r"(?i)^(proved|disproved|solved|decidable|verifiable)")


def parse_erdos_yaml_block(yaml_text: str, number: str) -> dict | None:
    m = re.search(rf'(?m)^- number: "{re.escape(number)}"\n(.*?)(?=^- number: |\Z)', yaml_text, flags=re.S)
    if not m:
        return None
    block = m.group(1)
    out: dict[str, str] = {}
    for key in ("status", "informal_status", "formal_status", "formalized"):
        mm = re.search(rf"(?m)^  {key}:\n((?:    .*\n?)+)", block)
        if mm:
            st = re.search(r'state:\s*"?([^"\n]+)"?', mm.group(1))
            lu = re.search(r'last_update:\s*"?([^"\n]+)"?', mm.group(1))
            out[key] = st.group(1) if st else ""
            out[key + "_date"] = lu.group(1) if lu else ""
    cm = re.search(r'(?m)^  comments:\s*"?(.*?)"?$', block)
    if cm:
        out["comments"] = cm.group(1)
    return out


def check_erdos_db(net: Net, p: Problem) -> SourceResult | None:
    if p.family != "erdos":
        return None
    name = "teorth/erdosproblems"
    status, text = net.get_text(ERDOS_YAML, timeout=60)
    if status != 200:
        return SourceResult(name, False, f"problems.yaml unreachable{_http(status)}")
    info = parse_erdos_yaml_block(text, p.number)
    link = f"https://www.erdosproblems.com/{p.number}"
    if not info:
        return SourceResult(name, True, "problem number not in database", "none", [link])
    st = info.get("status", "?")
    summary = f"status **{st}** (updated {info.get('status_date', '?')}); formal: {info.get('formal_status', '?')}"
    if info.get("comments"):
        summary += f"; comments: {info['comments']}"
    sig = "solved" if ERDOS_SOLVED.match(st) and not st.startswith("verifiable") else (
        "attempt" if st.startswith(("falsifiable", "verifiable")) else "open")
    return SourceResult(name, True, summary, sig, [link], info.get("status_date", ""))


def _http(status: int) -> str:
    return f" (HTTP {status})" if status else ""


def arxiv_query(p: Problem) -> str:
    n = p.number
    if p.family == "wowii":
        return f'(all:"Written on the Wall" OR all:Graffiti) AND all:"conjecture {n}"'
    if p.family == "erdos":
        return f'(all:"Erdos problem {n}" OR all:"Erdos problem #{n}" OR all:"Erdős problem {n}")'
    if p.family == "oeis":
        return f"all:{p.number}"
    return f'all:"{p.number}"'


ATOM = {"a": "http://www.w3.org/2005/Atom"}


def parse_arxiv_atom(xml_text: str, p: Problem) -> list[dict]:
    root = ET.fromstring(xml_text)
    out = []
    for e in root.findall("a:entry", ATOM):
        title = _one_line(e.findtext("a:title", "", ATOM), 160)
        summ = e.findtext("a:summary", "", ATOM)
        out.append({
            "title": title,
            "url": e.findtext("a:id", "", ATOM),
            "published": e.findtext("a:published", "", ATOM)[:10],
            "exact": bool(id_regex(p).search(title + " " + summ)),
        })
    return out


def check_arxiv(net: Net, p: Problem) -> SourceResult:
    q = urllib.parse.urlencode({"search_query": arxiv_query(p), "max_results": "10",
                                "sortBy": "submittedDate", "sortOrder": "descending"})
    status, text = net.get_text("https://export.arxiv.org/api/query?" + q)
    if status != 200:
        return SourceResult("arXiv", False, f"export.arxiv.org unreachable{_http(status)}")
    try:
        entries = parse_arxiv_atom(text, p)
    except ET.ParseError:
        return SourceResult("arXiv", False, "could not parse arXiv response")
    exact = [e for e in entries if e["exact"]]
    if not entries:
        return SourceResult("arXiv", True, "no papers found")
    links = [f"{e['url']} ({e['published']}) {e['title']}" for e in (exact or entries)[:5]]
    if exact:
        return SourceResult("arXiv", True, f"{len(exact)} paper(s) name it in title/abstract", "attempt", links,
                            exact[0]["published"])
    return SourceResult("arXiv", True, f"{len(entries)} loosely related paper(s), none name it exactly", "none", links)


def check_zenodo(net: Net, p: Problem) -> SourceResult:
    q = {"wowii": f'"WOWII {p.number}" OR "Graffiti {p.number}"',
         "erdos": f'"Erdos problem {p.number}" OR "Erdős problem {p.number}"',
         "oeis": p.number}.get(p.family, f'"{p.number}"')
    status, text = net.get_text("https://zenodo.org/api/records?" + urllib.parse.urlencode(
        {"q": q, "size": "10", "sort": "mostrecent"}))
    if status != 200:
        return SourceResult("Zenodo", False, f"zenodo.org unreachable{_http(status)}")
    try:
        hits = json.loads(text).get("hits", {}).get("hits", [])
    except json.JSONDecodeError:
        return SourceResult("Zenodo", False, "could not parse Zenodo response")
    good = []
    for h in hits:
        md = h.get("metadata", {})
        blob = md.get("title", "") + " " + re.sub(r"<[^>]+>", " ", md.get("description", ""))
        if id_regex(p).search(blob):
            good.append(f"{h.get('links', {}).get('self_html', h.get('doi_url', ''))} "
                        f"({md.get('publication_date', h.get('created', '')[:10])}) {_one_line(md.get('title', ''), 120)}")
    if not good:
        return SourceResult("Zenodo", True, "no records name it")
    return SourceResult("Zenodo", True, f"{len(good)} record(s) name it", "attempt", good[:5])


OEIS_SOLVED = re.compile(r"(?i)\b(?:proved|proven|proof|counterexample|disproved|is false|confirmed)\b")


def check_oeis(net: Net, p: Problem) -> SourceResult | None:
    if p.family != "oeis":
        return None
    status, text = net.get_text(f"https://oeis.org/search?q=id:{p.number}&fmt=json")
    link = f"https://oeis.org/{p.number}"
    if status != 200:
        return SourceResult("OEIS", False, f"oeis.org unreachable{_http(status)}", links=[link])
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        return SourceResult("OEIS", False, "could not parse OEIS response", links=[link])
    results = data if isinstance(data, list) else (data.get("results") or [])
    if not results:
        return SourceResult("OEIS", True, "entry not found", links=[link])
    e = results[0]
    lines = [ln for ln in e.get("comment", []) + e.get("extension", []) if OEIS_SOLVED.search(ln)]
    summary = f"last edited {e.get('time', '?')[:10]}, revision {e.get('revision', '?')}"
    if lines:
        summary += f"; {len(lines)} comment(s) mention proof/counterexample"
    return SourceResult("OEIS", True, summary, "attempt" if lines else "none",
                        [link] + [_one_line(ln, 200) for ln in lines[:3]], e.get("time", "")[:10])


# --------------------------------------------------------------------------------------
# Verdict + rendering
# --------------------------------------------------------------------------------------


@dataclass
class Card:
    problem: Problem
    checked: str
    verdict: str
    reason: str
    sources: list[SourceResult]
    repos: list[RepoFinding]


def _say(rs) -> str:
    return "says" if len(rs) == 1 else "say"


def verdict(sources: list[SourceResult], repos: list[RepoFinding]) -> tuple[str, str]:
    """Combine the evidence.  Order of trust: curated databases, sorry-free Lean, prose claims."""
    lean = [r for r in repos if any(f.lean_theorem for f in r.files)]
    # A prose claim only counts if the same repo doesn't also hedge it (open / partial / bounded).
    claims = [r for r in repos if {"proof", "disproof"} & set(r.kinds) and not {"open", "partial"} & set(r.kinds)]
    says_open = [r for r in repos if "open" in r.kinds]
    curated = [s for s in sources if s.signal == "solved" and s.name != "GitHub code search"]
    attempts = [s for s in sources if s.signal == "attempt"]
    unreachable = [s.name for s in sources if not s.reachable]

    def names(rs):
        return ", ".join(r.repo for r in rs[:3]) + (f" (+{len(rs) - 3})" if len(rs) > 3 else "")

    if curated:
        return "SOLVED (curated source)", "; ".join(f"{s.name}: {s.summary}" for s in curated)
    if lean:
        thms = list(dict.fromkeys(f"`{f.lean_theorem}`" for r in lean for f in r.files if f.lean_theorem))[:3]
        why = f"sorry-free Lean theorem(s) {', '.join(thms)} in {names(lean)}"
        if says_open:
            why += f"; but {names(says_open)} {_say(says_open)} it is still open, so check what exactly was proved"
        return "LIKELY SOLVED (Lean found)", why
    if claims and not says_open:
        return "LIKELY SOLVED", f"proof/disproof claims in {names(claims)}"
    if claims:
        return "CONTESTED", f"claims in {names(claims)}, but {names(says_open)} {_say(says_open)} it is still open"
    if repos or attempts:
        return "ATTEMPTS FOUND", f"{len(repos)} repo(s) mention it, no proof/disproof claim detected"
    if unreachable:
        return "NOTHING FOUND (incomplete)", f"could not reach: {', '.join(unreachable)}"
    return "NOTHING FOUND", "no source mentions it"


def check(net: Net, raw_id: str, exclude: list[str], max_files: int) -> Card:
    p = parse_problem(raw_id)
    net.log(f"checking {p.label}")
    gh_src, repos = search_github(net, p, exclude, max_files)
    sources = [gh_src, check_formal_conjectures(net, p)]
    for extra in (check_erdos_db(net, p), check_oeis(net, p)):
        if extra:
            sources.append(extra)
    sources += [check_arxiv(net, p), check_zenodo(net, p)]
    v, why = verdict(sources, repos)
    return Card(p, dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"), v, why, sources, repos)


ICON = {"SOLVED (curated source)": "🟥", "LIKELY SOLVED (Lean found)": "🟥", "LIKELY SOLVED": "🟧",
        "CONTESTED": "🟧", "ATTEMPTS FOUND": "🟨",
        "NOTHING FOUND": "🟩", "NOTHING FOUND (incomplete)": "⬜"}
KIND_LABEL = {"disproof": "counterexample/disproof", "proof": "proof", "open": "says still open",
              "partial": "partial/bounded search",
              "mention": "mention only"}


def render_markdown(c: Card, max_repos: int = 8) -> str:
    out = [f"## {ICON.get(c.verdict, '')} {c.problem.label}: {c.verdict}",
           f"_Checked {c.checked}._ {c.reason}", ""]
    if c.repos:
        out += ["| Repo | What it says | Commits mentioning it | Lean | Example |", "|---|---|---|---|---|"]
        for r in c.repos[:max_repos]:
            dates = (f"{r.first_commit} → {r.last_commit}" if r.first_commit
                     else (f"repo created {r.created}, pushed {r.pushed}" if r.created else "—"))
            lean = sorted({f.lean for f in r.files if f.lean})
            thm = next((f.lean_theorem for f in r.files if f.lean_theorem), "")
            if thm:
                lean = [f"sorry-free `{thm}`"]
            ex = r.files[0]
            for f in r.files:
                if r.kinds[0] in f.kinds:
                    ex = f
                    break
            snippet = ex.snippet.replace("|", "\\|")[:160]
            out.append(f"| [{r.repo}](https://github.com/{r.repo}) | {', '.join(KIND_LABEL[k] for k in r.kinds)} "
                       f"({len(r.files)} file{'s' if len(r.files) != 1 else ''}) | {dates} | {', '.join(lean) or '—'} "
                       f"| [{ex.path}]({ex.url}): “{snippet}” |")
        if len(c.repos) > max_repos:
            out.append(f"| … {len(c.repos) - max_repos} more repos | | | | |")
        out.append("")
    out += ["| Source | Result |", "|---|---|"]
    for s in c.sources:
        res = s.summary if s.reachable else f"⚠️ {s.summary}"
        if s.links:
            res += "<br>" + "<br>".join(s.links[:5])
        out.append(f"| {s.name} | {res} |")
    out.append("")
    return "\n".join(out)


def card_json(c: Card) -> dict:
    d = asdict(c)
    d["problem"] = asdict(c.problem)
    return d


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("ids", nargs="+", help='problem IDs, e.g. "WOWII 358" "Erdos 647" A262824')
    ap.add_argument("--json", action="store_true", help="print JSON instead of Markdown")
    ap.add_argument("--exclude-repo", action="append", default=None,
                    help=f"repo to ignore (default: {', '.join(DEFAULT_EXCLUDE)}); repeatable")
    ap.add_argument("--max-files", type=int, default=40, help="GitHub hits to download and re-check per problem")
    ap.add_argument("--cache-dir", default=os.path.expanduser("~/.cache/still-open"))
    ap.add_argument("--cache-hours", type=float, default=12)
    ap.add_argument("--no-cache", action="store_true")
    ap.add_argument("-q", "--quiet", action="store_true")
    a = ap.parse_args(argv)
    net = Net(None if a.no_cache else a.cache_dir, a.cache_hours, not a.quiet)
    cards = [check(net, i, a.exclude_repo or DEFAULT_EXCLUDE, a.max_files) for i in a.ids]
    if a.json:
        print(json.dumps([card_json(c) for c in cards], indent=2, ensure_ascii=False))
    else:
        print("\n".join(render_markdown(c) for c in cards))
    # Exit code: 0 nothing found, 1 attempts only, 2 some problem looks solved or contested.
    if any(c.verdict.startswith(("SOLVED", "LIKELY SOLVED", "CONTESTED")) for c in cards):
        return 2
    return 1 if any(c.verdict == "ATTEMPTS FOUND" for c in cards) else 0


if __name__ == "__main__":
    sys.exit(main())
