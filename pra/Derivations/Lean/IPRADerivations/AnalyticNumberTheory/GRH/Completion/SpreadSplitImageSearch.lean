import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainReader

/-! Project the retained group elements to each place. Test a
matrix word for occurrence by searching the original group,
without counting repeated copies of the same local matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

def header (z : PTm n) := fstT (sndT (sndT z))
def groupSize (z : PTm n) :=
  let t := header z
  survivors (fstT (fstT t)) (sndT (fstT t)) (sndT t)

def width (z : PTm n) := base (fstT (fstT (header z))) (sndT (fstT (header z)))

def groupAt (z g : PTm n) :=
  let t := header z
  groupWord (fstT (fstT t)) (sndT (fstT t)) (sndT t) g

def projection (z l g : PTm n) := digit (width z) (groupAt z g) l

def matchAt (K : PTm 2) : PTm 2 :=
  let t := sndT (var 1)
  let z := sndT t
  eqb (projection z (fstT t) (var 0)) (fstT (var 1)) * inst2 K (var 0) z

def imageBit (K : PTm 2) : PTm 2 :=
  exB (matchAt K) (groupSize (sndT (var 1))) (pairT (var 0) (var 1))

ipra_subst header
ipra_subst groupSize
ipra_subst width
ipra_subst groupAt
ipra_subst projection [subst_digit]

theorem match_at (K : PTm 2) (z l g w : PTm n) :
    Γ ⊢[PRAAx] inst2 (matchAt K) g (pairT w (pairT l z)) ≐
      eqb (projection z l g) w * inst2 K g z := by
  ipra_eval [matchAt,subst_projection]
  refine congrMul (.eqRefl _) (congrInst2 K (.eqRefl _) ?_)
  ipra_pair_simp

theorem image_at (K : PTm 2) (z l w : PTm n) :
    Γ ⊢[PRAAx] inst2 (imageBit K) w (pairT l z) ≐
      exB (matchAt K) (groupSize z) (pairT w (pairT l z)) := by
  ipra_eval [imageBit,exB,allB,subst_groupSize]

def live (K : PTm 2) (z g : PTm n) :=
  lt g (groupSize z) ⋏ neg (inst2 K g z ≐ zero)

ipra_subst live [neg]

theorem occurs (K : PTm 2) (z l g : PTm n) (h : Γ ⊢[PRAAx] live K z g) :
    Γ ⊢[PRAAx] neg (inst2 (imageBit K) (projection z l g) (pairT l z) ≐ zero) := by
  refine nz_of_one ((image_at _ _ _ _).eqTrans (ex_intro _ (.impI ?_) h.andE₁))
  have e := (match_at K z l g (projection z l g) (Γ := Γ)).eqTrans
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _))
  exact h.andE₂.wk.impE (e.wk.eqSymm.eqTrans .hyp0)

#print axioms match_at
#print axioms image_at
#print axioms occurs

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
