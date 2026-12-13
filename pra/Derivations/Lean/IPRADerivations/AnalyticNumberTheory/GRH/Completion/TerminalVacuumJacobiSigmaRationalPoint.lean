import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSignedCongr

/-! Any two presentations of the same rational point in the CM
basis have equivalent normalized names. A common refinement suffices
without computing either reduced fraction. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRationalPoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_symm cross_trans)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale)
open TerminalVacuumJacobiSigmaChartModulus (subst_sigma)
open TerminalVacuumJacobiSigmaMeshScale (sigma_scale)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem permute (B C d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] sigma (C*B) d H a b ≐ sigma (B*C) d H a b := by
  ipra_congr (sigma (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ : PTm 7)
    with [mul_comm C B,.eqRefl d,.eqRefl H,.eqRefl a.pos,.eqRefl a.neg,.eqRefl b.pos,.eqRefl b.neg]
    using [subst_sigma,ZT.subst]

private theorem refine_eq (B C : PTm n) (a u : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C*a) (ZT.ofNat B*u)) :
    Γ ⊢[PRAAx] ZT.eq (scaled C a) (scaled B u) := by
  ipra_lc ZT.toZ_eq (signed_scale (Γ := Γ) C a)+ZT.toZ_eq h-ZT.toZ_eq (signed_scale (Γ := Γ) B u)

theorem sigma_equiv (B C d H L : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hH : Γ ⊢[PRAAx] le one H) (hL : Γ ⊢[PRAAx] le one L)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C*a) (ZT.ofNat B*u))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C*b) (ZT.ofNat B*v)) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF sigmaF (sigma B d H a b) (sigma C d L u v) := by
  have left := sigma_scale C B d one H a b hC hB hd (le_refl _) hH
  have right := sigma_scale B C d one L u v hB hC hd (le_refl _) hL
  have same := sigma_congr (C*B) d one (scaled C a) (scaled C b) (scaled B u) (scaled B v)
    (Common.one_le_mul _ _ hC hB) hd (refine_eq B C a u ea) (refine_eq B C b v eb)
  have bridge := cross_data_congr _ _ _ _ _ _ (.eqRefl _)
    (permute B C d one (scaled B u) (scaled B v)) same
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ left) (cross_trans _ _ _ _ _ _ bridge right)

#print axioms sigma_equiv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRationalPoint
