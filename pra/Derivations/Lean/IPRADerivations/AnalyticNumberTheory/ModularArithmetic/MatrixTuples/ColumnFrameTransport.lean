import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFrameShear

/-! # Transport of the standard radical to a frame

For a basis K starting with P, write I for its inverse. The standard
radical between gK and I acts on the right of g by shears along P.
All these translates therefore give the same coset sum. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports

namespace PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a t P K I X : PTm n}

theorem blockShear_transport (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ a+t)
    (c : Γ ⊢[PRAAx] basisChange p N K I) (fst : Γ ⊢[PRAAx] mul p N N a K (headIn p a t) ≐ P)
    (hx : Γ ⊢[PRAAx] lt X (size p a t)) :
    let Y := mul p a t N X (tailOut p a t)
    let R := mul p a N N Y I
    Γ ⊢[PRAAx] mul p a N a R P ≐ zero ⋏
      mul p N N N K (mul p N N N (blockShear p N a t X) I) ≐ frameShear p N a P R := by
  intro Y R
  have u := le_trans Common.one_le_two hp
  have inv : Γ ⊢[PRAAx] mul p N N a I P ≐ headIn p a t :=
    (mul_eq _ _ _ _ (.eqRefl _) fst.eqSymm).eqTrans ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
      ((mul_eq _ _ _ _ c.andE₂.andE₂ (.eqRefl _)).eqTrans (unit_mul hp (headIn_lt u hn))))
  have shear : Γ ⊢[PRAAx] blockShear p N a t X ≐ frameShear p N a (headIn p a t) Y :=
    (blockShear_add hp hn hx).eqTrans (add_eq _ _ _ (.eqRefl _) (mul_assoc _ _ _ _ _ _ _ u))
  refine .andI ?_ ?_
  · exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) inv).eqTrans
      ((mul_assoc _ _ _ _ _ _ _ u).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_headIn hp hn)).eqTrans
        (mul_zero _ _ _ _ u))))
  · have e := (mul_eq p N N N shear (.eqRefl I)).eqTrans (frameShear_mul _ _ _ hp c.andE₂.andE₁)
    exact (mul_eq _ _ _ _ (.eqRefl _) e).eqTrans ((mul_add _ _ _ _ _ _ u).eqTrans
      (add_eq _ _ _ (basisChange_reverse hp c) ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
        (mul_eq _ _ _ _ fst (.eqRefl _)))))

#print axioms blockShear_transport

end PackedRectangle

namespace ColumnFrames.PrimaryFamily

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open PackedRectangle (size subst_size basisChange subst_basisChange headIn subst_headIn subst_mul
  blockShear_transport mul_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b z g P K I i j : PTm n} {D W : PTm 2}

theorem fixedAlong_between (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (_hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (_hP : Γ ⊢[PRAAx] lt P (size p N a))
    (c : Γ ⊢[PRAAx] basisChange p N K I)
    (fst : Γ ⊢[PRAAx] PackedRectangle.mul p N N a K (headIn p a (monus N a)) ≐ P)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (ei : Γ ⊢[PRAAx] tupleWord p N i ≐ PackedRectangle.mul p N N N (tupleWord p N g) K)
    (ej : Γ ⊢[PRAAx] tupleWord p N j ≐ I)
    (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g a P) :
    Γ ⊢[PRAAx] cosetFixedBetween D W p N a b z i j g := by
  unfold cosetFixedBetween
  ipra_enter [hx] with [hf,ha,hg,c,fst,hi,hj,ei,ej,fix] using [subst_field,Tuple.subst_total,
    subst_size,subst_basisChange,subst_mul,subst_headIn,subst_tupleWord,subst_fixedAlong,
    subst_cosetSum,subst_tupleMul,subst_radicalTuple]
  have u := le_trans Common.one_le_two hf.andE₁
  have r := blockShear_transport hf.andE₁ (eq_add_of_le ha) c fst hx
  have s := shearTuple_read hf (mul_lt _ _ _ _ _ u) r.andE₁
  have l := radical_tuple_lt (var 0) hf ha
  have m := tupleMul_lt hf l hj
  have f := (tupleWord_product hf l hj).eqTrans (PackedRectangle.mul_eq _ _ _ _ (radical_tuple_code _ hf ha) ej)
  have e := (tupleWord_product hf hi m).eqTrans ((PackedRectangle.mul_eq _ _ _ _ ei f).eqTrans
    ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
      (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) r.andE₂)))
  have h := (tupleWord_product hf hg s.andE₁).eqTrans (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) s.andE₂)
  have eq := tupleWord_injective hf (tupleMul_lt hf hi m) (tupleMul_lt hf hg s.andE₁) (e.eqTrans h.eqSymm)
  exact (cosetSum_eq _ _ _ _ _ _ eq).eqTrans (fixedAlong_at fix (mul_lt _ _ _ _ _ u) r.andE₁)

#print axioms fixedAlong_between

end ColumnFrames.PrimaryFamily

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
