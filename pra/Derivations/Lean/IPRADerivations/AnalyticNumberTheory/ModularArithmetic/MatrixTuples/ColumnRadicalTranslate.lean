import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMul
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalCorrelation

/-! # The packet sum depends only on the radical double coset -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b g h X Y z : PTm n} {D W : PTm 2}

def cosetSum (D W : PTm 2) (p N b z g : PTm n) :=
  sum (moved leftRadical (tuplePacket D W)) (size p b (monus N b))
    (pairT (leftData p N b g) (tupleData p N z))

ipra_subst cosetSum [subst_sum,subst_size,subst_leftData,subst_tupleData]

theorem cosetSum_eq (D W : PTm 2) (p N b z : PTm n) (e : Γ ⊢[PRAAx] g ≐ h) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ cosetSum D W p N b z h := by
  ipra_rw [e] using [subst_cosetSum]

theorem cosetSum_left (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (v : Γ ⊢[PRAAx] components D W p N z) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (hx : Γ ⊢[PRAAx] lt X (size p b (monus N b))) :
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N (radicalTuple p N b X) g) ≐ cosetSum D W p N b z g := by
  have a := tupleMul_lt hf (radical_tuple_lt X hf hb) hg
  have e : Γ ⊢[PRAAx] inst2 (radicalAction false) g (pairT X (orbitData p N b)) ≐
      tupleMul p N (radicalTuple p N b X) g :=
    (sampleMove_at _ _ _ _ _ _).eqTrans
      (congrInst2 _ (.eqRefl _) (congrPairT (radicalTuple_at _ _ _ _) (.eqRefl _)))
  exact (packet_orbit hf hb v a).eqTrans ((congrInst2 _ e.eqSymm (.eqRefl _)).eqTrans
    ((radical_total_fixed _ _ hf hb hx hg).eqTrans (packet_orbit hf hb v hg).eqSymm))

theorem cosetSum_right (D W : PTm 2) (z X : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N g (radicalTuple p N b X)) ≐ cosetSum D W p N b z g := by
  refine Prf.eqSymm (RationalPermutationSum.sum_eq (radical_permutation N b X hf.andE₁) ?_)
  unfold RationalPermutationSum.reindexes
  ipra_enter [hy] with [hf,hb,hg] using [subst_field,Tuple.subst_total,subst_inst2,subst_leftData,
    subst_pairT,subst_tupleData,subst_tupleMul,subst_radicalTuple,subst_radicalArgs,subst_size]
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  refine congrInst2 _ ((leftRadical_at _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (leftRadical_at _ _ _ _ _).eqSymm)) (.eqRefl _)
  exact (tupleMul_eq _ _ (.eqRefl _) (tupleMul_radical_move _ hf hb hy)).eqTrans
    (Tuple.permutation_assoc hf.andE₁ hg (radical_tuple_lt _ hf hb) (radical_tuple_lt _ hf hb)).eqSymm

#print axioms cosetSum_left
#print axioms cosetSum_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
