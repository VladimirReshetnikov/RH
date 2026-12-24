import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCommonScale
import IPRADerivations.Foundations.TermSums

/-! # A common scale for a fixed list of rational terms

The list fixes the number of inputs in Lean. Each denominator and the
product used to rescale the numerators are terms of iPRA. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCommonScale

open_ipra
open LeanProofs.IPRA.Foundations.TermSums (lprod subst_lprod)
open RationalArgmin (rationalLE)
open RationalArithmetic (represents)
open RationalDivision (positive)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (positive_nonneg)
open RationalSupMetric (denominatorOf denominatorOf_positive subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X : PTm n}

/-- The product of the decoded denominators, including repeated inputs. -/
def common (xs : List (PTm n)) : PTm n := lprod (xs.map denominatorOf)

theorem subst_common {m : ℕ} (σ : Fin n → PTm m) (xs : List (PTm n)) :
    Syn.subst σ (common xs) = common (xs.map (Syn.subst σ)) := by
  simp only [common, subst_lprod, List.map_map, Function.comp_def, subst_denominatorOf]

theorem common_positive (xs : List (PTm n)) : Γ ⊢[PRAAx] le one (common xs) := by
  induction xs with
  | nil => exact le_refl one
  | cons Y xs ih => exact Common.one_le_mul (denominatorOf Y) (common xs) (denominatorOf_positive Y) ih

theorem dvd_common (xs : List (PTm n)) (mem : X ∈ xs) :
    Γ ⊢[PRAAx] dvd (denominatorOf X) (common xs) := by
  induction xs with
  | nil => cases mem
  | cons Y xs ih =>
    change Γ ⊢[PRAAx] dvd (denominatorOf X) (denominatorOf Y * common xs)
    rcases List.mem_cons.mp mem with rfl | h
    · exact dvd_of_multiple (k := common xs) (.eqRefl _)
    · exact dvd_congr (mul_comm (common xs) (denominatorOf Y)) (dvd_mul_all _ (ih h))

theorem common_represents (xs : List (PTm n)) (hx : Γ ⊢[PRAAx] rationalLE scalarZero X)
    (mem : X ∈ xs) :
    Γ ⊢[PRAAx] represents X (ZT.ofNat (natPart (common xs) X)) (common xs) :=
  natPart_represents (dvd_common xs mem) hx

theorem common_of_positive (xs : List (PTm n)) (hp : Γ ⊢[PRAAx] positive X) (mem : X ∈ xs) :
    Γ ⊢[PRAAx] represents X (ZT.ofNat (natPart (common xs) X)) (common xs) ⋏
      le one (natPart (common xs) X) :=
  .andI (common_represents xs (positive_nonneg hp) mem)
    (natPart_positive (common_positive xs) (dvd_common xs mem) hp)

#print axioms subst_common
#print axioms common_positive
#print axioms dvd_common
#print axioms common_represents
#print axioms common_of_positive

end LeanProofs.IPRA.Analysis.RationalCommonScale
