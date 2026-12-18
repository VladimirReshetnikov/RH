import IPRADerivations.Algebra.FiniteFields.Words.CompanionBasis
import IPRADerivations.Algebra.FiniteFields.Words.CompanionInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportedUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportExtension

/-! # A primary weight on square matrices over a prime field

Use vanishing of outgoing Hom spaces to define the support. The weight
on this support is the alternating product through the predecessor of
the dimension of the companion intertwiner space. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct subst_alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H N t r T : PTm n}

def primarySupport (p N t d H T : PTm n) := homSupport p N t d T (companionMatrix p d H)

def primaryValue (p t d H T : PTm n) :=
  ZT.ofNat (primarySupport p t t d H T) *
    alternatingProduct (pw p d) (pred (homDimension p t d T H))

ipra_subst primarySupport [subst_homSupport,subst_companionMatrix]
ipra_subst primaryValue [ZT.subst_mul,ZT.subst_ofNat,subst_primarySupport,subst_alternatingProduct,
  subst_homDimension]

theorem primarySupport_cases (p N t d H T : PTm n) :
    Γ ⊢[PRAAx] (primarySupport p N t d H T ≐ zero) ⋎ (primarySupport p N t d H T ≐ one) :=
  homSupport_cases _ _ _ _ _ _

theorem primary_off (h : Γ ⊢[PRAAx] primarySupport p t t d H T ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p t d H T) (ZT.ofNat zero) := by
  unfold primaryValue
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat,natEq h]
  simp

theorem primary_on (h : Γ ⊢[PRAAx] primarySupport p t t d H T ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p t d H T)
      (alternatingProduct (pw p d) (pred (homDimension p t d T H))) := by
  unfold primaryValue
  ipra_rw [h] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat]
  apply ZT.derive
  simp

theorem primary_dimension (h : Γ ⊢[PRAAx] valid p d H)
    (ht : Γ ⊢[PRAAx] le one t) (hn : Γ ⊢[PRAAx] le t N) (ha : Γ ⊢[PRAAx] lt T (size p t t))
    (e : Γ ⊢[PRAAx] primarySupport p N t d H T ≐ one) :
    Γ ⊢[PRAAx] le one (homDimension p t d T H) :=
  homDimension_positive h (homSupport_nontrivial (base h) e ht hn ha)

theorem primary_unit (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (e : Γ ⊢[PRAAx] primarySupport p t t d H T ≐ one) :
    Γ ⊢[PRAAx] frameTest p t t T ≐ one :=
  homSupport_unit (base h) (le_refl _) (matrix_right_inverse h (nonzero_point h hn)) e

theorem primary_copies (r : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p (d*r) d H (copies p d r (companionMatrix p d H)))
      (alternatingProduct (pw p d) (pred r)) := by
  have a := homSupport_copies (d*r) r (companionMatrix p d H) (base h) h.andE₂.andE₁
  have e := primary_on (H := H) a
  ipra_rw [homDimension_copies _ h] at e using [ZT.subst_eq,subst_alternatingProduct]
  exact e

#print axioms primary_unit
#print axioms primary_copies

end LeanProofs.IPRA.Algebra.FiniteFields
