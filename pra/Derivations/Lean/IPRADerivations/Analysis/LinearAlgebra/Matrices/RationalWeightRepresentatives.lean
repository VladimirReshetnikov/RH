import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRoutedWeights
import IPRADerivations.Foundations.FiniteKeyLookup

/-! # Move weights to representatives without crossing the screen

Append a test bit to each key. Two indices with the same augmented
key share a representative and agree on the test. The key may vary
across samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives

open_ipra
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup hit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {key count A B : PTm 2} {N z i j k : PTm n}

def augmented (A B key : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  pairT (eqb (inst2 A (var 0) z) (inst2 B (var 0) z)) key

def representative (A B key count : PTm 2) : PTm 2 :=
  let F := augmented A B key
  lookup F (inst2 count (fstT (var 1)) (sndT (var 1))) (var 1) F

theorem augmented_at (A B key : PTm 2) (k i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (augmented A B key) k (pairT i z) ≐
      pairT (eqb (inst2 A k z) (inst2 B k z)) (inst2 key k (pairT i z)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT i z] (augmented A B key) ≐ _
  simp only [augmented,subst_pairT,subst_eqb,subst_inst2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair i z] using [subst_eqb,subst_inst2]

theorem test_at (A B key : PTm 2) (k i z : PTm n) :
    Γ ⊢[PRAAx] fstT (inst2 (augmented A B key) k (pairT i z)) ≐
      eqb (inst2 A k z) (inst2 B k z) :=
  (congrFst (augmented_at A B key k i z)).eqTrans (fst_pair _ _)

theorem read (A B key : PTm 2) (k : PTm n) (size : Γ ⊢[PRAAx] inst2 count i z ≐ N) :
    let F := augmented A B key
    let x := pairT i z
    Γ ⊢[PRAAx] inst2 (representative A B key count) k x ≐ lookup F N x (inst2 F k x) := by
  dsimp only
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT i z] (representative A B key count) ≐ _
  simp only [representative,subst_lookup,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair _ _,snd_pair _ _,size] using [subst_lookup,subst_inst2]

theorem found (A B key : PTm 2) (size : Γ ⊢[PRAAx] inst2 count i z ≐ N)
    (hk : Γ ⊢[PRAAx] lt k N) :
    let F := augmented A B key
    let x := pairT i z
    let j := inst2 (representative A B key count) k x
    Γ ⊢[PRAAx] lt j N ⋏ (inst2 F j x ≐ inst2 F k x) := by
  intro F x j
  have ok := hit hk (.eqRefl (inst2 F k x))
  have e := read A B key k size
  exact .andI (le_congr (congrSucc e.eqSymm) (.eqRefl _) ok.andE₁)
    ((congrInst2 F e (.eqRefl _)).eqTrans ok.andE₂)

theorem zero_at (W : PTm 2) (size : Γ ⊢[PRAAx] inst2 count i z ≐ N)
    (hk : Γ ⊢[PRAAx] lt k N)
    (dest : Γ ⊢[PRAAx] inst2 (representative A B key count) k (pairT i z) ≐ j)
    (ok : Γ ⊢[PRAAx] inst2 A j z ≐ inst2 B j z) :
    Γ ⊢[PRAAx] weightAt (omitWeights A B W) k i z ≐ scalarZero := by
  have same := (congrInst2 (augmented A B key) dest.eqSymm (.eqRefl _)).eqTrans
    (found A B key size hk).andE₂
  have bit := (test_at A B key k i z).eqSymm.eqTrans ((congrFst same.eqSymm).eqTrans
    ((test_at A B key j i z).eqTrans (eqb_of_eq ok)))
  exact (omitted_weight A B W k i z).eqTrans (condVal_one bit)

def collected (A B key count W : PTm 2) :=
  route (representative A B key count) count (omitWeights A B W)

theorem accepts (A B key W : PTm 2) (size : Γ ⊢[PRAAx] inst2 count i z ≐ N) :
    let tag := representative A B key count
    Γ ⊢[PRAAx] covers tag N N (pairT i z) ⋏
      respects tag (omitWeights A B W) A B N N z (pairT i z) := by
  intro tag
  apply Prf.andI
  · unfold covers tag
    ipra_enter [hk] with [size] using [subst_inst2,subst_pairT]
    exact (found A B key size hk).andE₁
  unfold respects tag
  ipra_enter [_hj,ok] with [size] using [subst_inst2,subst_pairT,subst_zeroFiber]
  unfold zeroFiber
  ipra_enter [hk,dest] with [size,ok] using [subst_inst2,subst_pairT,subst_scalarZero]
  exact zero_at W size hk dest ok

theorem balanced (A B key W : PTm 2) {J : PTm n}
    (sizes : Γ ⊢[PRAAx] widths count J z N) :
    Γ ⊢[PRAAx] weightBalance (omitWeights A B W) (omitWeights A B (collected A B key count W))
      N N J z z := by
  apply routed_balance
  refine .allI (.impI ?_)
  have size := sizes.allOpen.wk.impE Prf.hyp0
  exact .andI size (accepts A B key W size)

#print axioms balanced
#print axioms found
#print axioms zero_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives
