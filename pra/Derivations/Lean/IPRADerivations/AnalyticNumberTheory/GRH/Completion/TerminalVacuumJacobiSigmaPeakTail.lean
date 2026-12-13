import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakPair

/-! Geometric sum estimate for the original Jacobi window
after deleting its first two rows. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGeometricSumBounds (decay sum_bound_on)
open GaussianRationalFiniteSum (sum sum_canonical multiplyBody)
open GaussianRationalLowerBounds (cancel_bounded_product)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product bound_congr)
open QSumTactics (qsum_read_shift qsum_read_mul_left qsum_compile_mul_left)
open TerminalVacuumJacobiNormalizer (tailClock subst_tailClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator subst_lowerDenominator)
open TerminalVacuumJacobiWindow (body data subst_data)
open private lower_den_positive late_mono ninth_lower from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer

variable {n : ℕ} {Γ : List (Fm PTm n)}

def suffix (p q N c d L : PTm n) (u v : ZT n) :=
  sum (shiftBody (shiftBody body)) L (data p q N c d u v)

theorem suffix_bound (p q N c d L : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) (pLate : Γ ⊢[PRAAx] le (num 552) p)
    (qLate : Γ ⊢[PRAAx] le (tailClock c d L) (unit q)) :
    Γ ⊢[PRAAx] bounded (suffix p q N c d L u v) (num 72) (num 224*lowerDenominator c d) := by
  let t := shiftBody (shiftBody body)
  let f := multiplyBody t
  let x := data p q N c d u v
  let a : PTm n := radiusPoint one (num 9)
  let D := num 32*lowerDenominator c d
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (by ipra_le!) (lower_den_positive c d)
  have h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      decay f (var 0) (Syn.shift (pairT a x)) (Syn.shift D)) := by
    ipra_enter [hi] with [hN,hd,scale,pLate,qLate] using [a,x,D,subst_data,subst_lowerDenominator,subst_tailClock,unit,pw,
      GaussianDominantPairAlgebra.subst_radiusPoint]
    ipra_scope k sh Δ
    let A : PTm (n+1) := radiusPoint one (num 9)
    let D' := num 32*lowerDenominator (sh c) (sh d)
    let M := D'*pw (num 8) k
    let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
    let x' := data (sh p) (sh q) (sh N) (sh c) (sh d) (w u) (w v)
    have r := TerminalVacuumJacobiSigmaPeakPair.row (sh p) (sh q) (sh N) (sh c) (sh d) k (w u) (w v) hN hd scale pLate
      (le_trans (late_mono (sh c) (sh d) (succ k) (sh L) hi) qLate)
    have read := qsum_read_mul_left (Γ := Δ) t A k x' (qsum_read_shift (shiftBody body) k x'
      (qsum_read_shift body (succ k) x' (.eqRefl (inst2 body (succ (succ k)) x'))))
    have h9 : Δ ⊢[PRAAx] le one (num 9) := by ipra_le!
    have hM : Δ ⊢[PRAAx] le one M := Common.one_le_mul _ _
      (Common.one_le_mul _ _ (by ipra_le!) (lower_den_positive (sh c) (sh d)))
      (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
    have scaled := bounded_product _ _ _ _ _ _ h9 hM (radius_bounded one (num 9) h9) r
    have fit : Δ ⊢[PRAAx] le ((one*num 9)*M) (one*(num 9*M)) := by
      exact le_congr (by ipra_ring) (one_mul _).eqSymm (le_refl (num 9*M))
    change Δ ⊢[PRAAx] bounded (inst2 f k (pairT A x')) one M
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ h9 hM) hM fit scaled)
  have folded := sum_bound_on f L (pairT a x) D hD h
  have read := qsum_compile_mul_left (Γ := Γ) a t L x (.eqRefl (suffix p q N c d L u v))
  have bound := bound_congr (read.eqSymm.eqTrans (qmul_commutative a (suffix p q N c d L u v))) (.eqRefl _) (.eqRefl _) folded
  have cancel := cancel_bounded_product (suffix p q N c d L u v) a _ _ _ (sum_canonical _ _ _)
    (Common.one_le_mul _ _ (by ipra_le!) hD) (by ipra_le!) ninth_lower bound
  exact bound_congr (.eqRefl _) (by ipra_ring) (by unfold D; ipra_ring) cancel

#print axioms suffix_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakTail
