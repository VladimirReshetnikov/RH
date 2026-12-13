import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCut

/-! The product of two original Gaussian Jacobi windows differs from the skew cutoff by at most H² times a fixed constant divided by 2^(T²). -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open TerminalVacuumJacobiWindow (window body body_at data subst_data)
open TerminalVacuumJacobiIndex (paired subst_paired)
open TerminalVacuumJacobiSigmaParityRadius (radius subst_radius width subst_width)
open TerminalVacuumJacobiSigmaParityDirections (screened subst_screened errorCap subst_errorCap)
open TerminalVacuumJacobiSigmaParityCut (args subst_args innerBody inner_at outerBody outer_at skew)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst window [subst_data,subst_sum]

theorem row (p q N c e T L H j : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le one T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] le (radius N T b s) L) :
    Γ ⊢[PRAAx] distanceBounded (qmul (paired p q N c e a b j) (window p q N c e H r s))
      (sum TerminalVacuumJacobiSigmaParityCut.innerBody H (pairT j (TerminalVacuumJacobiSigmaParityCut.args p q N c e L a b r s))) (H*errorCap) (unit (T*T)) := by
  have h : Γ ⊢[PRAAx] termsDistance (multiplyBody body) TerminalVacuumJacobiSigmaParityCut.innerBody H
      (pairT (paired p q N c e a b j) (data p q N c e r s)) (pairT j (TerminalVacuumJacobiSigmaParityCut.args p q N c e L a b r s))
      errorCap (unit (T*T)) := by
    unfold termsDistance
    ipra_enter [_hk] with [hN,he,scale,hT,late,fit] using
      [subst_data,subst_paired,subst_args,subst_errorCap,subst_radius,subst_unit]
    ipra_scope k sh Δ
    let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
    have prod := (multiply_body_at (Γ := Δ) body
      (paired (sh p) (sh q) (sh N) (sh c) (sh e) (w a) (w b) (sh j)) k
        (data (sh p) (sh q) (sh N) (sh c) (sh e) (w r) (w s))).eqTrans
      (qmul_congr (.eqRefl _) (body_at _ _ _ _ _ _ _ _))
    have diff := TerminalVacuumJacobiSigmaParityDirections.error (sh p) (sh q) (sh N) (sh c)
      (sh e) (sh T) (sh L) (sh j) k (w a) (w b) (w r) (w s) hN he scale hT late fit
    exact distance_congr prod.eqSymm (TerminalVacuumJacobiSigmaParityCut.inner_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
      (.eqRefl _) (.eqRefl _) diff
  exact distance_congr (sum_multiply _ _ _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ (unit_positive _) h)

theorem product (p q N c e T L H : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le one T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] le (radius N T b s) L) :
    Γ ⊢[PRAAx] distanceBounded (qmul (window p q N c e H a b) (window p q N c e H r s))
      (skew p q N c e L H a b r s) (H*(H*errorCap)) (unit (T*T)) := by
  have h : Γ ⊢[PRAAx] termsDistance (multiplyBody body) TerminalVacuumJacobiSigmaParityCut.outerBody H
      (pairT (window p q N c e H r s) (data p q N c e a b)) (pairT H (TerminalVacuumJacobiSigmaParityCut.args p q N c e L a b r s))
      (H*errorCap) (unit (T*T)) := by
    unfold termsDistance
    ipra_enter [_hj] with [hN,he,scale,hT,late,fit] using
      [subst_data,subst_window,subst_args,subst_errorCap,subst_radius,subst_unit]
    ipra_scope j sh Δ
    let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
    have prod := (multiply_body_at (Γ := Δ) body
      (window (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (w r) (w s)) j
        (data (sh p) (sh q) (sh N) (sh c) (sh e) (w a) (w b))).eqTrans
      ((qmul_congr (.eqRefl _) (body_at _ _ _ _ _ _ _ _)).eqTrans (qmul_commutative _ _))
    have diff := row (sh p) (sh q) (sh N) (sh c) (sh e) (sh T) (sh L) (sh H)
      j (w a) (w b) (w r) (w s) hN he scale hT late fit
    exact distance_congr prod.eqSymm (TerminalVacuumJacobiSigmaParityCut.outer_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _) diff
  exact distance_congr ((sum_multiply _ _ _ _).eqTrans (qmul_commutative _ _))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (sum_distance _ _ _ _ _ _ _ (unit_positive _) h)

#print axioms row
#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityError
