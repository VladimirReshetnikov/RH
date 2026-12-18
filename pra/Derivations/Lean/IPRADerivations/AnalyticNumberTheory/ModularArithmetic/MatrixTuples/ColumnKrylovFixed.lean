import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylovPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylovSearch
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearExtension

/-! # Invariance under shears along every positive Krylov prefix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size subst_mul blockKrylov subst_blockKrylov blockKrylov_succ
  blockKrylov_one block_width_succ)
open LeanProofs.IPRA.Foundations.BoundedSyntax
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k P R L h t X Y S T : PTm n} {D W : PTm 2}

private def fixedSyntax (D W : PTm 2) (p N b z g k P : PTm n) : BFm n :=
  let q := Syn.shift p
  let m := Syn.shift N
  let l := Syn.shift k
  let J := Syn.shift P
  .all (size p k N) (.imp (.eq (PackedRectangle.mul q l m l (var 0) J) zero)
    (.eq (cosetSum D W q m (Syn.shift b) (Syn.shift z) (tupleMul q m (Syn.shift g) (shearTuple q m l J (var 0))))
      (cosetSum D W q m (Syn.shift b) (Syn.shift z) (Syn.shift g))))

private theorem fixed_formula (D W : PTm 2) (p N b z g k P : PTm n) :
    formula (fixedSyntax D W p N b z g k P) = fixedAlong D W p N b z g k P := by
  simp [fixedSyntax,formula,fixedAlong,Syn.shift,subst_size]

def orbitBlocks (p N b g i : PTm n) := blockKrylov p N b (tupleWord p N g) i

ipra_subst orbitBlocks [subst_blockKrylov,subst_tupleWord]

theorem orbitBlocks_step (p N b g i : PTm n) :
    Γ ⊢[PRAAx] orbitBlocks p N b g (succ i) ≐ grow p N b g (b*i) (orbitBlocks p N b g i) :=
  blockKrylov_succ _ _ _ _ _

theorem fixedAlong_first (D W : PTm 2) (z : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] fixedAlong D W p N b z g (b*one) (orbitBlocks p N b g one) := by
  unfold orbitBlocks
  ipra_rw [Common.mul_one_right _,blockKrylov_one _ _ _ (le_trans Common.one_le_two hf.andE₁)] using [subst_fixedAlong]
  exact fixedAlong_head _ _ _ hf hb hg

theorem fixedAlong_step (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (ih : Γ ⊢[PRAAx] fixedAlong D W p N b z g (b*i) (orbitBlocks p N b g i)) :
    Γ ⊢[PRAAx] fixedAlong D W p N b z g (b*succ i) (orbitBlocks p N b g (succ i)) := by
  ipra_rw [orbitBlocks_step] using [subst_fixedAlong]
  exact fixedAlong_grow hf hb hg v (block_width_succ _ _) ih

theorem fixedAlong_blocks (i : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] fixedAlong D W p N b z g (b*succ i) (orbitBlocks p N b g (succ i)) := by
  have all : Γ ⊢[PRAAx] Fm.all (formula (fixedSyntax D W (Syn.shift p) (Syn.shift N)
      (Syn.shift b) (Syn.shift z) (Syn.shift g) (Syn.shift b * succ (var 0))
      (orbitBlocks (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift g) (succ (var 0))))) := by
    refine Foundations.BoundedSyntaxInduction.induction_of_formula _ (fixed_formula _ _ _ _ _ _ _ _ _) ?_ ?_
    · ipra_simpa_inst [subst_fixedAlong,subst_orbitBlocks,PTm.subst_mul,PTm.subst_succ] using fixedAlong_first D W z hf hb hg
    · have h := hf.shift
      have e := hb.shift
      have a := hg.shift
      have r := v.shift
      simp only [Fm.shift, subst_field, subst_le, Tuple.subst_total, subst_lt, subst_components,one,
        PTm.subst_zero,PTm.subst_succ] at h e a r
      simpa only [subst_fixedAlong,subst_orbitBlocks,Syn.subst_var,Syn.repl_zero,subst_repl_shift,
        PTm.subst_mul,PTm.subst_succ] using
        fixedAlong_step (p := Syn.shift p) (N := Syn.shift N) (b := Syn.shift b) (z := Syn.shift z)
          (g := Syn.shift g) h.wk e.wk a.wk r.wk (i := succ (var 0)) Prf.hyp0
  ipra_simpa_inst [fixed_formula,subst_fixedAlong,subst_orbitBlocks,PTm.subst_mul,PTm.subst_succ] using all.allE i

#print axioms fixedAlong_step
#print axioms fixedAlong_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
