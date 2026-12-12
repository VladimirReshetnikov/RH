import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! A quantitative nonvanishing test for the same paired
determinants. A floor of 2/B on each pair leaves 1/B after an
individual comparison. A further error at most 1/(2 B^m) preserves
nonvanishing of the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (qzero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianScalarDeterminant (scalarDet)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalCrossProduct (term body pack product body_at subst_pack)

namespace TerminalCrossLower

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floors (T c b N k m B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ lower
    (term (Syn.shift T) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
    (one+one) (Syn.shift B))

theorem persist (x y B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le B D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one D)
    (low : Γ ⊢[PRAAx] lower y (one+one) B) :
    Γ ⊢[PRAAx] lower x one B :=
  lower_after_error y x one one B (le_refl _) hB low
    (distance_symmetric x y one B hB (distance_radius_mono x y one D one B
      (le_trans hB h) hB (mul_le_mul_left one h) near))

theorem separate (x y B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (two*B) D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one D)
    (low : Γ ⊢[PRAAx] lower y one B) :
    Γ ⊢[PRAAx] neg (x ≐ qzero) := by
  have hd : Γ ⊢[PRAAx] le one D := by ipra_le sl h + sl hB + 𝔞 B
  have bound : Γ ⊢[PRAAx] lt B D := by
    change Γ ⊢[PRAAx] le (succ B) D
    ipra_le sl h + sl hB
  have close := distance_symmetric x y one D hd near
  refine .impI ?_
  have small := (distance_zero_iff y one D hd.wk).iffMp
    (distance_congr (.eqRefl _) Prf.hyp0 (.eqRefl _) (.eqRefl _) close.wk)
  have bad := lower_upper_order y one B one D hB.wk hd.wk low.wk small
  exact le_lt_absurd _ (le_congr (one_mul _) (one_mul _) bad) bound.wk

theorem supplied (T c b N k m B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] floors T c b N k m B) :
    Γ ⊢[PRAAx] lower (product T c b N k m) one (pw B m) := by
  refine uniform_product_lower body m (pack T c b N k) B hB ?_
  unfold factorsLower
  ipra_enter [hi] with [hB] using [subst_pack]
  ipra_scope i sh Δ shifting [T,c,b,N,k]
  exact lower_congr (body_at T' c' b' N' k' i).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalLowerOrder.lower_mono _ _ _ _ _ hB hB
      (mul_le_mul_right _ (le_add_right one one)) (h.allOpen.wk.impE hi))

end TerminalCrossLower

namespace TerminalOrbitCeiling.Data

variable {Γ : List (Fm PTm 1)} (z : Data)

def nonzero := RationalPrimeValuation.nonzero z.rational

theorem nonzero_at (x B D : PTm 1)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (two*B) D)
    (near : Γ ⊢[PRAAx] distanceBounded (scalarDet z.matrix z.degree) x one D)
    (low : Γ ⊢[PRAAx] lower x one B) :
    Γ ⊢[PRAAx] z.nonzero :=
  RationalDeterminantPrimeProduct.determinant_numerator_positive (multiplicationMatrix z.F z.G z.degree)
    z.degree (TerminalCrossLower.separate _ _ _ _ hB h near low)

theorem nonzero_of_product (T c b N k B D : PTm 1)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (two*pw B z.degree) D)
    (near : Γ ⊢[PRAAx] distanceBounded (scalarDet z.matrix z.degree)
      (product T c b N k z.degree) one D)
    (low : Γ ⊢[PRAAx] TerminalCrossLower.floors T c b N k z.degree B) :
    Γ ⊢[PRAAx] z.nonzero :=
  z.nonzero_at _ _ _ (pw_one_le hB _) h near (TerminalCrossLower.supplied _ _ _ _ _ _ _ hB low)

#print axioms TerminalCrossLower.persist
#print axioms nonzero_of_product

end TerminalOrbitCeiling.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
