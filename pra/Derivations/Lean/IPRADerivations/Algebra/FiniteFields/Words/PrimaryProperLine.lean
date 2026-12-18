import IPRADerivations.Foundations.SignedSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearBasis
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryLine

/-! # A primary weight cancels along the line radical of a proper cyclic subspace -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open WordField (valid base subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H q k l t A B D T Z K J X Y y : PTm n}

open LeanProofs.IPRA.Foundations.SignedSplit (params block)

variable {g : ZB}

def shearValues (g : ZB) (p N d H q A y : PTm n) :=
  let s := fun u : PTm n => Syn.shift u
  Fm.all (lt (var 0) (size (s p) one (s q)) ⟶ ZT.eq (g.val (var 0) (s y))
    (primaryValue (s p) (s N) (s d) (s H)
      (mul (s p) (s N) (s N) (s N) (s A) (shear (s p) (s N) (s q) (var 0)))))

ipra_subst shearValues [Syn.shift_subst,Syn.subst_shift,subst_size,ZT.subst_eq,ZB.subst_val,
  subst_primaryValue,subst_mul,subst_shear]

theorem shearValues_at (e : Γ ⊢[PRAAx] shearValues g p N d H q A y)
    (hx : Γ ⊢[PRAAx] lt X (size p one q)) :
    Γ ⊢[PRAAx] ZT.eq (g.val X y) (primaryValue p N d H (mul p N N N A (shear p N q X))) := by
  ipra_elim e at X with [hx] using [shearValues,subst_size,ZT.subst_eq,ZB.subst_val,
    subst_primaryValue,subst_mul,subst_shear]

theorem primary_conjugation_of_eq (h : Γ ⊢[PRAAx] valid p d H)
    (b : Γ ⊢[PRAAx] basisChange p N K J) (e : Γ ⊢[PRAAx] conjugate p N K J A ≐ B) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p N d H A) (primaryValue p N d H B) := by
  ipra_rw [e.eqSymm] using [ZT.subst_eq,subst_primaryValue]
  exact ZT.derive (ZT.toZ_eq (primary_conjugation _ h b)).symm

theorem properLine_entry (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ one+q)
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t A D Z T K J)
    (e : Γ ⊢[PRAAx] shearValues g p N d H q A y)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) (hy : Γ ⊢[PRAAx] lt Y (size p one t)) :
    let E := mul p k k k D (shear p k l X)
    Γ ⊢[PRAAx] ZT.eq ((block splitShearBody g).val Y (params (size p one t) (splitShearData p N q l t K J) y X))
      (primaryValue p N d H (triangular p N k t E (lineBlock p k l t E Z Y) T)) := by
  have hp := base h
  have u := le_trans Common.one_le_two hp
  have r := splitShear_range N q l t K J u
  have m := splitShear_size p (properLine_width a hn)
  have b := Foundations.BoundedInverse.bounded_into_at _ _ _ _ _ r (lt_congr (.eqRefl _) m.eqSymm
    (Foundations.FiniteSetExponential.pair_lt hx hy))
  apply ZT.derive
  rw [ZT.toZ_eq (Foundations.SignedSplit.block_at _ _ _ _ _ _ _),ZT.toZ_eq (shearValues_at e b)]
  exact ZT.toZ_eq (primary_conjugation_of_eq h a.andE₂.andE₁.andE₁ (properLine_product hp hn a hx hy))

theorem properLine_block (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ one+q)
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t A D Z T K J)
    (e : Γ ⊢[PRAAx] shearValues g p N d H q A y) (hx : Γ ⊢[PRAAx] lt X (size p one l)) :
    Γ ⊢[PRAAx] ZT.eq ((block splitShearBody g).sum (size p one t)
      (params (size p one t) (splitShearData p N q l t K J) y X)) (ZT.ofNat zero) := by
  have hp := base h
  have u := le_trans Common.one_le_two hp
  have c := a.andE₂.andE₂.andE₂
  have r := shear_companion_frame hp a.andE₁.andE₂.andE₁ hx c.andE₁ c.andE₂
  refine primary_line_sum (Z := Z) h a.andE₁.andE₁ a.andE₁.andE₂.andE₁ a.andE₁.andE₂.andE₂
    (mul_lt _ _ _ _ _ u) a.andE₂.andE₂.andE₁.andE₂ r.andE₁ r.andE₂ ?_
  unfold lineValues
  ipra_enter [hy] with [h,hn,a,e,hx] using [subst_valid,subst_properLineBasis,subst_shearValues,subst_size,
    ZT.subst_eq,ZB.subst_val,subst_primaryValue,subst_triangular,subst_lineBlock,subst_mul,subst_shear,
    Foundations.SignedSplit.subst_params,subst_splitShearData]
  exact properLine_entry h hn a e hx hy

theorem primary_proper_line (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ one+q)
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t A D Z T K J)
    (e : Γ ⊢[PRAAx] shearValues g p N d H q A y) :
    Γ ⊢[PRAAx] ZT.eq (g.sum (size p one q) y) (ZT.ofNat zero) := by
  have hp := base h
  have b := a.andE₂.andE₁
  have m := properLine_width a hn
  refine Foundations.SignedSplit.cancel (splitShear_size p m)
    (splitShear_range N q l t K J (le_trans Common.one_le_two hp))
    (splitShear_permutation hp hn m b.andE₁ b.andE₂.andE₁) ?_
  ipra_enter [hx] with [h,hn,a,e] using [subst_valid,subst_properLineBasis,subst_shearValues,subst_size,
    Foundations.SignedSplit.subst_params,subst_splitShearData,ZB.subst_sum]
  exact properLine_block h hn a e hx

#print axioms primary_proper_line

end LeanProofs.IPRA.Algebra.FiniteFields
