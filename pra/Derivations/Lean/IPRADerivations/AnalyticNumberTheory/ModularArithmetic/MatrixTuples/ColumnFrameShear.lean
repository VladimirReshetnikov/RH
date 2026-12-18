import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMixedProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMeetTransfer

/-! # Radical translates along an arbitrary frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_mul subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size frameTest frameShear subst_frameShear frameShear_lt
  frameShear_kernel subst_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k P R L h : PTm n} {D W : PTm 2}

def shearTuple (p N k P R : PTm n) := frameTuple p N (frameShear p N k P R)

ipra_subst shearTuple [subst_frameTuple,subst_frameShear]

theorem frameShear_frame (hf : Γ ⊢[PRAAx] field p N)
    (hr : Γ ⊢[PRAAx] lt R (size p k N)) (h : Γ ⊢[PRAAx] PackedRectangle.mul p k N k R P ≐ zero) :
    Γ ⊢[PRAAx] frameTest p N N (frameShear p N k P R) ≐ one := by
  refine frame_of_kernel hf (le_refl _) (frameShear_lt _ _ _ _ (le_trans Common.one_le_two hf.andE₁)) ?_
  ipra_enter [hx,e] with [hf,hr,h] using [subst_field,subst_size,subst_mul,subst_frameShear]
  exact frameShear_kernel hf.andE₁ hr h hx e

theorem shearTuple_read (hf : Γ ⊢[PRAAx] field p N)
    (hr : Γ ⊢[PRAAx] lt R (size p k N)) (h : Γ ⊢[PRAAx] PackedRectangle.mul p k N k R P ≐ zero) :
    Γ ⊢[PRAAx] lt (shearTuple p N k P R) (Tuple.total p N one) ⋏
      tupleWord p N (shearTuple p N k P R) ≐ frameShear p N k P R :=
  frameTuple_read hf (frameShear_lt _ _ _ _ (le_trans Common.one_le_two hf.andE₁)) (frameShear_frame hf hr h)

/-- Every right shear with image in P and killing P preserves this single coset sum. -/
def fixedAlong (D W : PTm 2) (p N b z g k P : PTm n) :=
  let q := Syn.shift p
  let m := Syn.shift N
  let l := Syn.shift k
  let J := Syn.shift P
  Fm.all (lt (var 0) (size q l m) ⟶ PackedRectangle.mul q l m l (var 0) J ≐ zero ⟶
    cosetSum D W q m (Syn.shift b) (Syn.shift z) (tupleMul q m (Syn.shift g) (shearTuple q m l J (var 0))) ≐
    cosetSum D W q m (Syn.shift b) (Syn.shift z) (Syn.shift g))

ipra_subst fixedAlong [Syn.shift_subst,Syn.subst_shift,subst_size,subst_mul,subst_cosetSum,
  subst_tupleMul,subst_shearTuple]

theorem fixedAlong_at (f : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P)
    (hr : Γ ⊢[PRAAx] lt R (size p k N)) (h : Γ ⊢[PRAAx] PackedRectangle.mul p k N k R P ≐ zero) :
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N g (shearTuple p N k P R)) ≐
      cosetSum D W p N b z g := by
  ipra_elim f at R with [hr,h] using [fixedAlong,subst_size,subst_mul,subst_cosetSum,
    subst_tupleMul,subst_shearTuple]

theorem cosetSum_mixed (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (v : Γ ⊢[PRAAx] components D W p N z) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one)) (hl : Γ ⊢[PRAAx] lt L (size p b (monus N b)))
    (f : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P)
    (hr : Γ ⊢[PRAAx] lt R (size p k N)) (r : Γ ⊢[PRAAx] PackedRectangle.mul p k N k R P ≐ zero)
    (e : Γ ⊢[PRAAx] tupleWord p N h ≐ PackedRectangle.mul p N N N (radicalCode p N b L)
      (PackedRectangle.mul p N N N (tupleWord p N g) (frameShear p N k P R))) :
    Γ ⊢[PRAAx] cosetSum D W p N b z h ≐ cosetSum D W p N b z g := by
  have l := radical_tuple_lt L hf hb
  have a := shearTuple_read hf hr r
  have m := tupleMul_lt hf hg a.andE₁
  have c := (tupleWord_product hf hg a.andE₁).eqTrans (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) a.andE₂)
  have t := (tupleWord_product hf l m).eqTrans (PackedRectangle.mul_eq _ _ _ _ (radical_tuple_code _ hf hb) c)
  have eq := tupleWord_injective hf hh (tupleMul_lt hf l m) (e.eqTrans t.eqSymm)
  exact (cosetSum_eq _ _ _ _ _ _ eq).eqTrans
    ((cosetSum_left hf hb v m hl).eqTrans (fixedAlong_at f hr r))

#print axioms shearTuple_read
#print axioms fixedAlong_at
#print axioms cosetSum_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
