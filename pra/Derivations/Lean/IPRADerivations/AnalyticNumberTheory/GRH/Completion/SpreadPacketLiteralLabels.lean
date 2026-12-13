import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetOriginal

/-! Program a two-valued address row. At the distinguished embedding the two weights and amplitude are read from three fixed labels of the actual sample pool. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul qmul_canonical canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalGeneratorProjection (target subst_target)
open TerminalLatticeSample (get subst_get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labels (W m i z o a A : PTm n) :=
  target (get W z) m i ≐ qzero ⋏ target (get W o) m i ≐ qone ⋏
    target (get W a) m i ≐ naturalPoint A
ipra_subst labels

def choose (z h i j : PTm n) := eqb i j*h + monus one (eqb i j)*z
ipra_subst choose

theorem hit (z h i j : PTm n) (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] choose z h i j ≐ h := by
  unfold choose
  ipra_rw [eqb_of_eq e,monus_self]
  ipra_ring

theorem miss (z h i j : PTm n) (e : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] choose z h i j ≐ z := by
  unfold choose
  ipra_rw [eqb_of_ne e,monus_zero]
  ipra_ring

theorem switch (W m i z o a A u v : PTm n) (e : Γ ⊢[PRAAx] labels W m i z o a A) :
    Γ ⊢[PRAAx] target (get W (choose z o u v)) m i ≐ delta u v := by
  ipra_cases (eq_or_ne u v) as [yes,no] with [e]
  · ipra_rw [hit _ _ _ _ yes] using [subst_target,subst_get]
    exact e.andE₂.andE₁.eqTrans (delta_equal _ _ yes).eqSymm
  · ipra_rw [miss _ _ _ _ no] using [subst_target,subst_get]
    exact e.andE₁.eqTrans (delta_unequal _ _ no).eqSymm

theorem amplitude (W m i z o a A u v : PTm n) (e : Γ ⊢[PRAAx] labels W m i z o a A) :
    Γ ⊢[PRAAx] target (get W (choose z a u v)) m i ≐ qmul (naturalPoint A) (delta u v) := by
  ipra_cases (eq_or_ne u v) as [yes,no] with [e]
  · ipra_rw [hit _ _ _ _ yes] using [subst_target,subst_get]
    exact e.andE₂.andE₂.eqTrans ((qmul_congr (.eqRefl _) (delta_equal _ _ yes)).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)))).eqSymm
  · ipra_rw [miss _ _ _ _ no] using [subst_target,subst_get]
    exact e.andE₁.eqTrans ((qmul_congr (.eqRefl _) (delta_unequal _ _ no)).eqTrans (qmul_zero_right _)).eqSymm

#print axioms hit
#print axioms miss
#print axioms switch
#print axioms amplitude

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
