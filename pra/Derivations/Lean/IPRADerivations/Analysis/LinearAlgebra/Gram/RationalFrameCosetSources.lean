import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetMap

/-! # Compare coset positions using a catalogue of source forms and actions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open RationalLocalQuotient (difference_of_sum)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalResidualBlock (integer_of_matEq)
variable {L D B Y H : PTm n}

open RationalLatticeBox (rectKey_congr rectKey_mul_left rectKey_lt subst_rectKey)
open RationalIntegralBlocks (integer_identity)
variable {A : PTm n}

open LeanProofs.IPRA.Foundations.FilteredEnumeration (included rank eq_of_rank_transport)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalPrimeValuation (subst_nonzero)

namespace CosetTable

variable {k m : PTm n}

variable {P : CosetTable}

open RationalLatticeBox (rectKey)
variable {F : PTm 2} {J T h : PTm n}

def listed (F : PTm 2) (H T ctx : PTm n) :=
  neg (inst2 F (pairT H T) ctx ≐ zero)

def atForm (P : CosetTable) (F : PTm 2) (G H J Z M q t h ctx : PTm n) :=
  Fm.all (listed F (Syn.shift H) (var 0) (Syn.shift ctx) ⟶
    P.acceptsChanges (Syn.shift G) (Syn.shift H) (Syn.shift J) (var 0)
      (Syn.shift Z) (Syn.shift M) (Syn.shift q) (Syn.shift t) (Syn.shift h) (Syn.shift ctx))

def fromSource (P : CosetTable) (F : PTm 2) (G J Z M q t h ctx : PTm n) :=
  Fm.all (P.atForm F (Syn.shift G) (var 0) (Syn.shift J)
    (Syn.shift Z) (Syn.shift M) (Syn.shift q) (Syn.shift t) (Syn.shift h) (Syn.shift ctx))

def marked (P : CosetTable) (F : PTm 2) (G J X Z M q t h ctx m : PTm n) :=
  P.ready M q ctx ⋏ P.labelled X M q ctx m ⋏ listed F G J ctx ⋏
    P.fromSource F G J Z M q t h ctx

ipra_subst listed
ipra_subst atForm [Syn.subst_shift,Syn.shift_subst,subst_listed,subst_acceptsChanges]
ipra_subst fromSource [Syn.subst_shift,Syn.shift_subst,subst_atForm]
ipra_subst marked [subst_ready,subst_labelled,subst_listed,subst_fromSource]

theorem changes_at (ok : Γ ⊢[PRAAx] P.fromSource F G J Z M q t h ctx)
    (r : Γ ⊢[PRAAx] listed F H T ctx) :
    Γ ⊢[PRAAx] P.acceptsChanges G H J T Z M q t h ctx := by
  have form : Γ ⊢[PRAAx] P.atForm F G H J Z M q t h ctx := by
    ipra_elim ok at H using [fromSource,subst_atForm]
  ipra_elim form at T with [r] using [atForm,subst_listed,subst_acceptsChanges]

theorem marked_eq (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (l : Γ ⊢[PRAAx] P.marked F G J X Z M q t h ctx m)
    (r : Γ ⊢[PRAAx] P.marked F H T Y Z M q t h ctx m)
    (iso : Γ ⊢[PRAAx] residueEquiv G H J T X Y B A Z M q t h) :
    Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M := by
  have types := changes_at l.andE₂.andE₂.andE₂ r.andE₂.andE₂.andE₁
  have pair := accepts_of_inverse types (inverse_of_residue iso)
  exact match_labels hm x y l.andE₁ l.andE₂.andE₁ r.andE₂.andE₁ iso pair.andE₁ pair.andE₂

#print axioms marked_eq

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
