# `Algebra/FiniteFields`

General finite-field and mod-`p` polynomial theorems in `Prf PRAAx` (outside `GRH/`):

- [`CyclotomicRoots.lean`](CyclotomicRoots.lean): modular equivalence `rmod(X^j − 1) = 0 ↔ x^j = 1` (`power_of_rmod`, `rmod_of_power`), unit property of roots (`member_of_root`), iterated Frobenius (`frobenius_iter`, `power_pred_pw`), and Bézout gcd powers (`power_comb`, `power_gcd`).
- [`FormalDerivative.lean`](FormalDerivative.lean): the truncated formal derivative `pderiv` modulo `p`, coefficient and degree-drop laws (`pderiv_lt`, `pderiv_coef`, `pderiv_low`), the product rule (`pderiv_mul`), `D(X^g − 1) = g · X^{g − 1}` (`pderiv_cyc`), `p ∤ p^K − 1` (`not_dvd_pred_pw`), and squarefreeness of `X^g − 1` (`not_sq_dvd_cyc`).
- [`FrobeniusDegree.lean`](FrobeniusDegree.lean): Frobenius degree divisibility over `WordField`: `x^(p^K) = x` implies `e ∣ K` (`degree_dvd_of_frobenius_fix`), and `x^g = 1` with `1 ≤ g ∣ p^K − 1` implies `e ∣ K` (`degree_dvd_of_power_one`).
