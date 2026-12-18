import IPRADerivations.Algebra.FiniteFields.Words.PrimaryWeight
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularCancellation
import IPRADerivations.Foundations.SignedIncidence

/-! # Cancellation of primary values across a proper block decomposition

The off-diagonal block does not affect primary support. When both
diagonal blocks are supported, each has positive intertwiner dimension.
Use the upper dimension as the initial height and a computed basis for
the lower space to run the successive lift averages. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Combinatorics.FrameMoments (subst_alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d H A D T X Y x : PTm n} {f : ZB}

theorem primary_change_block (Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] primarySupport p N N d H (triangular p N m t D X T) ≐ one) :
    Γ ⊢[PRAAx] primarySupport p N N d H (triangular p N m t D Y T) ≐ one :=
  homSupport_extension Y hp hn (homSupport_submodule hp hn h) (homSupport_quotient hp hn h)

private theorem change_off (Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] primarySupport p N N d H (triangular p N m t D X T) ≐ zero) :
    Γ ⊢[PRAAx] primarySupport p N N d H (triangular p N m t D Y T) ≐ zero := by
  ipra_cases (primarySupport_cases p N N d H (triangular p N m t D Y T)) as [no,yes] with [hp,hn,h]
  · exact no
  exact one_ne_zero _ ((primary_change_block X hp hn yes).eqSymm.eqTrans h)

private theorem hom_level (h : Γ ⊢[PRAAx] valid p d H)
    (a : Γ ⊢[PRAAx] primarySupport p N N d H A ≐ one)
    (e : Γ ⊢[PRAAx] ZT.eq (f.val X x) (primaryValue p N d H A)) :
    Γ ⊢[PRAAx] homLevel f p N d A (companionMatrix p d H) X x := by
  unfold homLevel
  ipra_enter [v] with [h,a,e] using [subst_valid,subst_primarySupport,subst_primaryValue,
    subst_companionMatrix,subst_homCount,ZT.subst_eq,ZB.subst_val,subst_alternatingProduct]
  ipra_rw [(homDimension_eq h v.eqSymm).eqSymm] using [ZT.subst_eq,subst_alternatingProduct]
  apply ZT.derive
  exact (ZT.toZ_eq e).trans (ZT.toZ_eq (primary_on a))

def triangularValues (f : ZB) (p N m t d H D T x : PTm n) :=
  let s := fun u : PTm n => Syn.shift u
  Fm.all (lt (var 0) (size (s p) (s m) (s t)) ⟶
    ZT.eq (f.val (var 0) (s x)) (primaryValue (s p) (s N) (s d) (s H)
      (triangular (s p) (s N) (s m) (s t) (s D) (var 0) (s T))))

ipra_subst triangularValues [Syn.shift_subst,Syn.subst_shift,subst_size,ZT.subst_eq,ZB.subst_val,
  subst_primaryValue,subst_triangular]

theorem triangularValues_at (e : Γ ⊢[PRAAx] triangularValues f p N m t d H D T x)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] ZT.eq (f.val X x) (primaryValue p N d H (triangular p N m t D X T)) := by
  ipra_elim e at X with [hx] using [triangularValues,subst_size,ZT.subst_eq,ZB.subst_val,
    subst_primaryValue,subst_triangular]

theorem primary_triangular_sum (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (a : Γ ⊢[PRAAx] lt D (size p m m)) (b : Γ ⊢[PRAAx] lt T (size p t t))
    (e : Γ ⊢[PRAAx] triangularValues f p N m t d H D T x) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (size p m t) x) (ZT.ofNat zero) := by
  ipra_cases (primarySupport_cases p N N d H (triangular p N m t D zero T))
    as [off,on] with [h,hn,hm,ht,a,b,e]
  · apply ZT.derive
    refine (Foundations.SignedIncidence.constant_sum (K := ZT.ofNat zero) ?_).trans (by simp)
    ipra_enter [hx] with [h,hn,off,e] using [subst_valid,subst_primarySupport,subst_triangular,
      subst_size,subst_triangularValues]
    apply ZT.derive
    exact (ZT.toZ_eq (triangularValues_at e hx)).trans (ZT.toZ_eq (primary_off (change_off _ (base h) hn off)))
  have hp := base h
  have hd := primary_dimension h hm (le_of_eq_add hn) a (homSupport_submodule hp hn on)
  have hk := primary_dimension h ht (le_of_eq_add (hn.eqTrans (add_comm _ _))) b
    (homSupport_quotient hp hn on)
  refine cancel_hom_levels hp h.andE₂.andE₁ hn hd hk (field_chart h) (field_system h)
    (homCount_dimension _ _ h) (companion_basis _ _ h) ?_
  ipra_enter [hx] with [h,hn,on,e] using [subst_valid,subst_primarySupport,subst_triangular,subst_size,
    subst_homLevel,subst_companionMatrix,subst_triangularValues]
  exact hom_level h (primary_change_block _ (base h) hn on) (triangularValues_at e hx)

#print axioms primary_change_block
#print axioms primary_triangular_sum

end LeanProofs.IPRA.Algebra.FiniteFields
