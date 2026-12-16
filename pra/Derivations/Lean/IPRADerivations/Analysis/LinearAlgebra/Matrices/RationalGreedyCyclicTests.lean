import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedCyclicTest

/-! # Uniform bounds for the greedy orbit of a cyclic block

The same list of translates and the same pivot columns work for all
tests and primes. Each incoming block is charged once locally and
the squared length cap is independent of the number of steps. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedy199Param subst_greedy199Param
  translateBlockBody inst2_translateBlockBody)
open RationalIndependentColumns (selectedBlock selectedRank columnCap subst_columnCap
  imageCaps greedy_cap)
open RationalLocalClearing (clearCost subst_clearCost localBudget greedy_cost)
open RationalOrthogonalBasis (subst_absorbRank subst_absorbBasis)
open RationalBlockMatrices (subst_subMat)

ipra_subst selectedRank [subst_absorbRank]
ipra_subst selectedBlock [subst_subMat,subst_absorbBasis]

def reducedAt (p H R Y Z T A L m k f a b : PTm n) :=
  invariantFamily H Z T L k f ⋏ columnCap H Z L k a ⋏
    matEq (matMul Z (product T k f) L k k) (matMul (matMul R A L m m) Y L m k) L k ⋏
    le (clearCost p Z L k) b

ipra_subst reducedAt [subst_invariantFamily,subst_columnCap,subst_matEq,subst_matMul,
  subst_product,subst_clearCost]

def reducedTests (U Z : PTm 2) (p H R Y T L N m k f a b y x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    reducedAt (Syn.shift p) (Syn.shift H) (Syn.shift R) (Syn.shift Y) (inst2 Z (var 0) (Syn.shift x))
      (Syn.shift T) (inst2 U (var 0) (Syn.shift y)) (Syn.shift L) (Syn.shift m) (Syn.shift k)
      (Syn.shift f) (Syn.shift a) (Syn.shift b))

ipra_subst reducedTests [Syn.shift_subst,Syn.subst_shift]

theorem reduced_at {U Z : PTm 2} {p H R Y T L N m k f a b y x g : PTm n}
    (h : Γ ⊢[PRAAx] reducedTests U Z p H R Y T L N m k f a b y x)
    (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] reducedAt p H R Y (inst2 Z g x) T (inst2 U g y) L m k f a b := by
  ipra_elim h at g with [hg] using [reducedTests,subst_reducedAt,subst_inst2]

theorem greedy_tests (U Z : PTm 2) (p G H R Y T L N m k f a b s y x j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hsym : Γ ⊢[PRAAx] symmetric H L) (hpiv : Γ ⊢[PRAAx] positivePivots H L)
    (e : Γ ⊢[PRAAx] commuting T k f) (int : Γ ⊢[PRAAx] integralFamily p T k f)
    (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] reducedTests U Z p H R Y T L N m k f a b y x)
    (enough : Γ ⊢[PRAAx] le s (selectedRank G Y m k)) :
    let V := selectedBlock G Y m k s
    let z := greedy199Param G (metricGram G V m s) V m s y
    let B := greedyBasis (translateBlockBody U) G N m s z j
    let r := greedyRank (translateBlockBody U) G N m s z j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] columnCap H W L r (bound a f) ⋏ le (clearCost p W L r) (j*b) := by
  intro V z B r W
  suffices tests : Γ ⊢[PRAAx] imageCaps (translateBlockBody U) H R L N m s z (bound a f) ⋏
      localBudget (translateBlockBody U) p R L N m s z b from
    .andI (greedy_cap _ _ _ _ _ _ _ _ _ _ j sym piv hN tests.andE₁).andE₂
      (greedy_cost _ _ _ _ _ _ _ _ _ _ j hp sym piv hN tests.andE₂).andE₂
  unfold imageCaps localBudget z V
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hg] with [hp,sym,piv,hsym,hpiv,e,int,h,enough] using
      [subst_prime,subst_symmetric,subst_positivePivots,subst_commuting,subst_integralFamily,
        subst_reducedTests,subst_selectedRank,subst_selectedBlock,subst_inst2,subst_matMul,
        subst_clearCost,subst_columnCap,subst_bound,subst_greedy199Param,subst_metricGram]
    ipra_scope g sh Δ shifting [p,G,H,R,Y,T,L,m,k,f,a,s,y]
    have atg := reduced_at h hg
    have both := translated_test U p' G' H' R' Y' _ T' L' m' k' f' a' s' g y' hp sym piv hsym hpiv
      e int atg.andE₁ atg.andE₂.andE₁ atg.andE₂.andE₂.andE₁ enough
    first | exact both.andE₁ | exact le_trans both.andE₂ atg.andE₂.andE₂.andE₂

#print axioms greedy_tests

end LeanProofs.IPRA.Analysis.RationalCyclicAction
