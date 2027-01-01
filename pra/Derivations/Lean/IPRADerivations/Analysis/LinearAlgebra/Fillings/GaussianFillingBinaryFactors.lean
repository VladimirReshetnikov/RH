import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianBinaryCorner
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Testing a product of minors one factor at a time

An untouched slot contributes one. A slot with a single replacement
compares the indicated pair of bits. One disagreement kills the whole
product. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianBinaryCorner (bit matrix_corner testRow test_minor)
open GaussianInitialSelectors (initialRows replacedRows)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero)
open GaussianRationalProductAlgebra (oneTerms product_one_of_terms product_zero_at)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianScalarDeterminant (subst_scalarDet)
open TerminalFillingMinorAction (subst_minorTable)
open TerminalFillingProductAction (dimension height)
open private factors from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors

variable {n : ℕ} {Γ : List (Fm PTm n)} {D V P Q i m h B a b u w o k : PTm n}

theorem principal_factor
    (hm : Γ ⊢[PRAAx] dimension (entry D i) ≐ m)
    (hk : Γ ⊢[PRAAx] height (entry D i) ≐ k) (fit : Γ ⊢[PRAAx] le k m)
    (hv : Γ ⊢[PRAAx] entry V i ≐ GaussianBinaryCorner.matrix w o B h m)
    (hp : Γ ⊢[PRAAx] entry P i ≐ initialRows k) (hq : Γ ⊢[PRAAx] entry Q i ≐ initialRows k) :
    Γ ⊢[PRAAx] factor D V P Q i ≐ qone := by
  dsimp only [factor]
  ipra_rw [hm,hk,hv,hp,hq] using [subst_scalarDet,subst_minorTable]
  exact GaussianCornerMinors.principal (matrix_corner _ _ _ _ _) fit

theorem binary_factor
    (hm : Γ ⊢[PRAAx] dimension (entry D i) ≐ m)
    (hh : Γ ⊢[PRAAx] height (entry D i) ≐ h) (room : Γ ⊢[PRAAx] le (h+two*B) m)
    (hv : Γ ⊢[PRAAx] entry V i ≐ GaussianBinaryCorner.matrix w o B h m)
    (hp : Γ ⊢[PRAAx] entry P i ≐ replacedRows h a (testRow u o B h a b))
    (hq : Γ ⊢[PRAAx] entry Q i ≐ initialRows h)
    (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] factor D V P Q i ≐ delta (bit u o B a b) (bit w o B a b) := by
  dsimp only [factor]
  ipra_rw [hm,hh,hv,hp,hq] using [subst_scalarDet,subst_minorTable]
  exact test_minor _ _ _ ha hb room

theorem value_zero_of_factor {d : PTm n} (hi : Γ ⊢[PRAAx] lt i d)
    (e : Γ ⊢[PRAAx] factor D V P Q i ≐ qzero) :
    Γ ⊢[PRAAx] value D V P Q d ≐ qzero :=
  product_zero_at _ d i _ hi ((factor_at _ _ _ _ _).eqTrans e)

theorem value_one_of_factors {M : PRAModel} {z : M.V} {D V P Q d : PTm 1}
    (gen : Generated M z) (all : ∀ i, lt i d ∈ theory M z → (factor D V P Q i ≐ qone) ∈ theory M z) :
    (value D V P Q d ≐ qone) ∈ theory M z := by
  have h : oneTerms factors d (pairT (pairT D V) (pairT P Q)) ∈ theory M z := by
    unfold oneTerms
    ipra_model_enter gen [i,hi] using [Fm.subst_eq,subst_inst2,subst_qone]
    ipra_derive [e := all i hi]
    exact (factor_at _ _ _ _ _).eqTrans e
  ipra_derive [h]
  exact product_one_of_terms _ _ _ h

#print axioms principal_factor
#print axioms binary_factor
#print axioms value_zero_of_factor
#print axioms value_one_of_factors

end LeanProofs.IPRA.Analysis.GaussianFillingAction
