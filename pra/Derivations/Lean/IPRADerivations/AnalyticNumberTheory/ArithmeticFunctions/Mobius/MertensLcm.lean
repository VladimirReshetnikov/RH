import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationExt
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MertensChebyshev
import IPRADerivations.Foundations.MixedRadix

/-!
# The product form of the Chebyshev identity for the Mertens function

Packet: `analytic-number-theory/mertens-ipra`, `identities.tex`, `thm:totient-chebyshev`:

  "Its multiplicative form in positive rationals is `∏_{a=1}^{N} a^{M(q_N(a))} = lcm(1, …, N)` … Move negative
  powers to the other side to obtain a natural-number equality."

With `M = M⁺ − M⁻` (`MobiusFloor.MP`, `MN`) and `P^±(N) = ∏_{a=1}^{N} a^{M^±(⌊N/a⌋)}` the natural-number equality is

    P⁺(N) = lcm(1, …, N) · P⁻(N)                                              (**`mertens_lcm_product`**).

* `pmB`, `Pp`, `Pp_pos`: the products and their positivity;
* `lw_prod`: `L_w(∏_{i < K} (i+1)^{e_i}) = ∑_{i < K} e_i L_w(i+1)` for every weight `w` (`ValuationExt.lw_pow`,
  `FactorialLambda.lw_mul`), by induction on `K` in the given context;
* `rowsum`: the sums of `MertensChebyshev.chebyshev_mertens` in this form;
* `lw_product`: `L_w(P⁺(N)) = L_w(lcm(1, …, N) · P⁻(N))` for every weight `w`, from `chebyshev_mertens` and
  `LcmUpto.psi_lcm` (`ψ_w(N) = L_w(lcm(1, …, N))`);
* `val_product`: at the weight `[q = p]` this is `v_p(P⁺(N)) = v_p(lcm(1, …, N) · P⁻(N))` for every prime `p`
  (`ValuationExt.lw_delta`), which is the packet's comparison of the coefficients of `log p`;
* the equality follows by `ValuationExt.val_ext`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.MertensLcm

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val prime_of_isP pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (Bs bS inst2_bS RB)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusSummatory (gS inst2_gS)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw Lam ellB lamB)
open LeanProofs.IPRA.AnalyticNumberTheory.MuLambda (lw_one)
open LeanProofs.IPRA.AnalyticNumberTheory.MertensChebyshev (LwB chebyshev_mertens mertens_term)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationExt (val_ext dW lw_delta lw_pow)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The products -/

/-- `(i + 1)^{B_b(⌊N/(i+1)⌋)}` with `B_b(m) = ∑_{k ≤ m} b(k)`, over `0 = i`, `1 = N`. -/
def pmB (b : PTm 2) : PTm 2 := pw (succ (var 0)) (ap2 (sumF (bS b)) (quo (var 1) (succ (var 0))) zero)

theorem inst2_pm (b : PTm 2) (i N : PTm n) :
    inst2 (pmB b) i N = pw (succ i) (Bs b (quo N (succ i)) zero) := by simp [inst2, pmB]

/-- `∏_{i < K} (i + 1)^{B_b(⌊N/(i+1)⌋)}`; at `K = N`, `b = μ^±` it is `∏_{a=1}^{N} a^{M^±(⌊N/a⌋)}`. -/
abbrev Pp (b : PTm 2) (K N : PTm n) : PTm n := ap2 (prodF (pmB b)) K N

alias succ_pos := Common.succ_pos

theorem Pp_pos (b : PTm 2) (K N : PTm n) : Γ ⊢[PRAAx] Pp b K N ≐ succ (pred (Pp b K N)) := by
  refine prod_pos_bounded (pmB b) N K ?_
  ipra_enter [_hi]; rw [inst2_pm]; exact pw_pos' (succ_pos _) _

/-! ## The weight of the product -/

/-- `B_b(⌊N/(i+1)⌋) · L_w(i + 1)`, over `0 = i`, `1 = ⟨N, y⟩`. -/
def tB (b w : PTm 2) : PTm 2 :=
  ap2 (sumF (bS b)) (quo (fstT (var 1)) (succ (var 0))) zero *
    ap2 (sumF (ellB w)) (succ (succ (var 0))) (pairT (succ (var 0)) (sndT (var 1)))

theorem inst2_t (b w : PTm 2) (i z : PTm n) :
    inst2 (tB b w) i z = Bs b (quo (fstT z) (succ i)) zero * Lw w (succ i) (sndT z) := by
  simp [inst2, tB]

theorem t_at (b w : PTm 2) (i N y : PTm n) :
    Γ ⊢[PRAAx] inst2 (tB b w) i (pairT N y) ≐ Bs b (quo N (succ i)) zero * Lw w (succ i) y := by
  rw [inst2_t]; ipra_pair_simp

theorem step_alg {L LP LE S S' E Lw1 : PTm n} (h1 : Γ ⊢[PRAAx] L ≐ LP + LE) (h2 : Γ ⊢[PRAAx] LE ≐ E * Lw1)
    (ih : Γ ⊢[PRAAx] LP ≐ S) (h3 : Γ ⊢[PRAAx] S' ≐ S + E * Lw1) : Γ ⊢[PRAAx] L ≐ S' := by
  exact (h1.eqTrans (congrAdd ih h2)).eqTrans h3.eqSymm

/-- `L_w(∏_{i < K} (i+1)^{e_i}) = ∑_{i < K} e_i · L_w(i + 1)`. -/
theorem lw_prod (b w : PTm 2) (N y K : PTm n) :
    Γ ⊢[PRAAx] Lw w (Pp b K N) y ≐ ap2 (sumF (tB b w)) K (pairT N y) := by
  ipra_induct K using [subst_ap2, subst_pairT]
  · ipra_rw [prod_zero (pmB b) _, lw_one w _, sum_zero _ _]
  · refine step_alg ((congrLw w _ ?_).eqTrans
        (lw_mul w (y := Syn.shift y) (Pp_pos b (var 0) (Syn.shift N)) (pw_pos' (succ_pos (var 0)) _)))
      (lw_pow w (succ_pos (var 0)) (Bs b (quo (Syn.shift N) (succ (var 0))) zero) (Syn.shift y))
      Prf.hyp0 ((sum_succ' (tB b w) (var 0) (Syn.shift (pairT N y))).eqTrans
        (congrAdd (.eqRefl _) (by rw [shift_pairT]; exact t_at b w (var 0) (Syn.shift N) (Syn.shift y))))
    rw [← inst2_pm]; exact Foundations.MixedRadix.prod_succ' _ _ _

/-! ## The sums of the Chebyshev identity -/

theorem Bs_aP (m y : PTm n) : Γ ⊢[PRAAx] Bs aPB m y ≐ Bs aPB m zero := by
  ipra_sum_congr; simp [inst2_bS, inst2_aP]; exact .eqRefl _

theorem Bs_aN (m y : PTm n) : Γ ⊢[PRAAx] Bs aNB m y ≐ Bs aNB m zero := by
  ipra_sum_congr; simp [inst2_bS, inst2_aN]; exact .eqRefl _

theorem row_alg {s L B B' : PTm n} (hs : Γ ⊢[PRAAx] s ≐ one) (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] (s * L) * B ≐ B' * L := by
  ipra_rw! [hs, hB, one_mul L]

/-- `∑_{a ≤ N} [a ≥ 1] L_w(a) B_b(⌊N/a⌋) = ∑_{i < N} B_b(⌊N/(i+1)⌋) L_w(i + 1)` for a body `b` whose summatory
function does not depend on the parameter. -/
theorem rowsum (b w : PTm 2)
    (hb : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (m y : PTm k), Δ ⊢[PRAAx] Bs b m y ≐ Bs b m zero) (N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (RB (LwB w) b)) (succ N) (pairT N y) ≐ ap2 (sumF (tB b w)) N (pairT N y) := by
  have z0 : Γ ⊢[PRAAx] inst2 (RB (LwB w) b) zero (pairT N y) ≐ zero := by
    ipra_rw [mertens_term w b zero N y, sg_zero, zero_mul, zero_mul]
  have sh : Γ ⊢[PRAAx] ap2 (sumF (shiftBody (RB (LwB w) b))) N (pairT N y) ≐
      ap2 (sumF (tB b w)) N (pairT N y) := by
    ipra_sum_congr; rw [inst2_shiftBody]
    exact (mertens_term w b (succ (var 0)) (Syn.shift N) (Syn.shift y)).eqTrans
      ((row_alg (sg_succ _) (hb _ _)).eqTrans (t_at b w _ _ _).eqSymm)
  ipra_rw [sum_shift, z0, sh, zero_add]

/-- `∑_{n ≤ N} [n ≥ 1] Λ_w(n) = L_w(lcm(1, …, N))`. -/
theorem psi_sg (w : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (gS (LamB w))) (succ N) y ≐ Lw w (lcmu N) y := by
  refine Prf.eqTrans ?_ (psi_lcm w N y)
  ipra_sum_congr; rw [inst2_gS, inst2_LamB]
  ipra_cases (zero_or_succ (var 0)) as [he, hs]
  · ipra_rw [he, lam_zero w _, mul_zero]
  · ipra_rw [(congrSg hs).eqTrans (sg_succ _), one_mul]

/-! ## The product form -/

/-- `L_w(P⁺(N)) = L_w(lcm(1, …, N) · P⁻(N))` for every weight `w`. -/
theorem lw_product (w : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] Lw w (Pp aPB N N) y ≐ Lw w (lcmu N * Pp aNB N N) y := by
  have rP := rowsum (Γ := Γ) aPB w (fun _ _ => Bs_aP _ _) N y
  have rN := rowsum (Γ := Γ) aNB w (fun _ _ => Bs_aN _ _) N y
  ipra_rw [lw_prod, ← rP, chebyshev_mertens, psi_sg, rN, ← lw_prod, ← lw_mul w (lcmu_pos N) (Pp_pos aNB N N)]

/-- `v_p(P⁺(N)) = v_p(lcm(1, …, N) · P⁻(N))` for every prime `p`. -/
theorem val_product {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (N : PTm n) :
    Γ ⊢[PRAAx] val p (Pp aPB N N) ≐ val p (lcmu N * Pp aNB N N) :=
  (lw_delta hp (Pp_pos aPB N N)).eqSymm.eqTrans ((lw_product dW N p).eqTrans
    (lw_delta hp (Combinatorics.Binomial.pos_mul (lcmu_pos N) (Pp_pos aNB N N))))

/-- **`thm:totient-chebyshev`, product form**: `∏_{a=1}^{N} a^{M⁺(⌊N/a⌋)} = lcm(1, …, N) · ∏_{a=1}^{N} a^{M⁻(⌊N/a⌋)}`,
that is `∏_{a=1}^{N} a^{M(⌊N/a⌋)} = lcm(1, …, N)`. -/
theorem mertens_lcm_product (N : PTm n) : Γ ⊢[PRAAx] Pp aPB N N ≐ lcmu N * Pp aNB N N := by
  refine val_ext (Pp_pos aPB N N) (Combinatorics.Binomial.pos_mul (lcmu_pos N) (Pp_pos aNB N N)) ?_
  ipra_enter [hp]; exact val_product (prime_of_isP hp) _

end LeanProofs.IPRA.AnalyticNumberTheory.MertensLcm
