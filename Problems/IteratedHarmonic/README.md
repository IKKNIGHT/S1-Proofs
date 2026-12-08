# Iterated harmonic numbers are never integers (arXiv:2303.02832, `j = 2`)

**Status: partial result.** The conjecture is still open. To our knowledge the reduction below is new. The paper gives only numerical
evidence for `j = 2, 3`, and the Left to Solve dossier for this problem lists a `p`-adic argument only as an untested idea.
GitHub search (`tools/still_open`, 2026-12-08) found no proof.

`h₁(n) = H_n`, and `h_j(n) = ∑_{k ≤ n} 1/(k h₁(k) ⋯ h_{j-1}(k))`. The conjecture says `h_j(n) ∉ ℤ` for `j, n ≥ 2`.

## General result (Lean: `PadicReduction.lean`, no `sorry`, standard axioms only)
* **`h2_not_int_window`.** If `p` is prime and `v_p(h₂(p-1)) < 0`, then `h₂(n) ∉ ℤ` for every `p-1 ≤ n ≤ 2p-1`.
  The reason is that `H_{p-1}` is `p`-integral. For `p ≤ k < 2p`, `v_p(H_k) = -1`, so every new term `1/(k H_k)` is `p`-integral.
* **`h2_not_int_of_star`.** Combined with Bertrand's postulate, the window lemma shows that the whole `j = 2` conjecture follows from
  **(★): `v_p(h₂(p-1)) < 0` for every prime `p ≥ 3`.**

## Evidence for (★) (computation only, not a proof)
Computing `h₂(p-1)` mod `p³`, (★) holds for every prime `3 ≤ p < 10⁶`. Four primes (11, 43, 1153, 333517) need a closer look
because `p² | H_k` for some `k < p-1`. For these we checked (★) with arithmetic mod `p⁵`. The Wolstenholme prime 16843 is harmless.
Code: `Attempts/Round2-searches/iterated_harmonic_padic.c` and `iterated_harmonic_bad_primes.py`. Log: `iterated_harmonic_padic_1e6.log`.
Proving (★) for all `p` looks about as hard as other Wolstenholme-type questions.

## Finite range (Lean: `Proof.lean`, `Interval.lean`, certified enclosures)
`iterated_harmonic_not_int`: `h_j(n) ∉ ℤ` for all `j ≥ 2`, `2 ≤ n ≤ 5000`. This is a finite check, not a result.
Floating-point crossings: `h₂` passes 2 at `n = 12` and 3 at `n = 2197`; `h₃` passes 2 at `n = 769`; `h₄ < 2` up to `n = 2³¹`.
`gen_certs.py` regenerates `IntervalCert.lean`.
