import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTrialHom

/-! # A bijection of filtered indices for a triangular intertwining equation

Both directions use the same pair of primitive recursive maps. Only
solutions of the respective tests need to be carried back exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (retractsVia)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m d t k T B w z y : PTm n}
variable {U S E : PTm 2}

def assembleProgram (U S : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  assembleLift U S (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT b) (var 0) (fstT (sndT b)) (sndT (sndT b))

def indexProgram (E : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  indexLift E (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (var 0) (sndT (var 1))

theorem assembleProgram_at (U S : PTm 2) (p m d t k w z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (assembleProgram U S) i (dims p m d t (pairT k (pairT w z))) ≐
      assembleLift U S p m d t k i w z := by
  unfold dims
  ipra_eval [assembleProgram,subst_assembleLift]

theorem indexProgram_at (E : PTm 2) (p m d t y A : PTm n) :
    Γ ⊢[PRAAx] inst2 (indexProgram E) A (dims p m d t y) ≐ indexLift E p m d t A y := by
  unfold dims
  ipra_eval [indexProgram,subst_indexLift]

theorem lifts_retract (D X : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y) :
    Γ ⊢[PRAAx] retractsVia (liftTest U S) homTest (assembleProgram U S) (indexProgram E)
      (candidates p m d k) (size p N d) (liftArgs p m d t k D B X w z)
      (homData p N d (triangular p N m t D X T) B)
      (dims p m d t (pairT k (pairT w z))) (dims p m d t y) := by
  unfold retractsVia
  ipra_enter [hi,hit] with [hp,hn,h] using
    [subst_parametrizesHom,subst_candidates,subst_size,subst_liftArgs,subst_homData,subst_triangular,subst_dims]
  ipra_scope i sh Δ shifting [p,m,d,t,k,w,z]
  have e := assembleProgram_at (Γ := Δ) U S p' m' d' t' k' w' z' i
  have ok := liftTest_hom hp hn h hi hit
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (assembleLift_lt _ _ _ _ _ _ _ hp hn))
    (.andI (.impI (ok.wk.impE ((congrInst2 _ e.wk.eqSymm (.eqRefl _)).eqTrans .hyp0))) ?_)
  exact (congrInst2 _ e (.eqRefl _)).eqTrans
    ((indexProgram_at _ _ _ _ _ _ _).eqTrans (index_assemble hp h hi))

theorem intertwiners_retract (D X : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] spansHom U S E p d t k T B w z y) :
    Γ ⊢[PRAAx] retractsVia homTest (liftTest U S) (indexProgram E) (assembleProgram U S)
      (size p N d) (candidates p m d k) (homData p N d (triangular p N m t D X T) B)
      (liftArgs p m d t k D B X w z) (dims p m d t y) (dims p m d t (pairT k (pairT w z))) := by
  unfold retractsVia
  ipra_enter [ha,ok] with [hp,hn,h] using
    [subst_spansHom,subst_candidates,subst_size,subst_liftArgs,subst_homData,subst_triangular,subst_dims]
  ipra_scope A sh Δ shifting [p,m,d,t,y,T]
  have e := indexProgram_at (Γ := Δ) E p' m' d' t' y' A
  have a := hom_index hp hn h ha ok
  refine .andI (lt_congr e.eqSymm (.eqRefl _) a.andE₁) (.andI ?_ ?_)
  · have hit := hom_liftTest (T := T') hp hn
      (.impI (ok.wk.impE ((congrInst2 _ a.andE₂.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0)))
    exact .impI (hit.wk.impE ((congrInst2 _ e.wk.eqSymm (.eqRefl _)).eqTrans .hyp0))
  · exact (congrInst2 _ e (.eqRefl _)).eqTrans
      ((assembleProgram_at _ _ _ _ _ _ _ _ _ _).eqTrans a.andE₂)

#print axioms lifts_retract
#print axioms intertwiners_retract

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
