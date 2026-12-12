import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFactorProduct

/-! Generate the entire chain certificate from a word. Each
stored pair contains the running product and the following factor.
The extra final factor is never used by the transition test. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadNeighborTriangularBasis (subst_triangular)
open SpreadMatrixTrace (subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {e k : PTm n}

def pairBody : PTm 2 :=
  let N := fstT (var 1)
  let d := sndT (var 1)
  pairT (running d N (var 0)) (letter d N (succ (var 0)))

def certificate (e N : PTm n) :=
  pairT (fstT e) (sequence pairBody (succ (fstT e)) (pairT N e))

ipra_subst certificate [subst_sequence]

theorem stored (N : PTm n) (hk : Γ ⊢[PRAAx] le k (fstT e)) :
    Γ ⊢[PRAAx] entry (sndT (certificate e N)) k ≐ pairT (running e N k) (letter e N (succ k)) := by
  have a : Γ ⊢[PRAAx] lt k (succ (fstT e)) := Common.lt_succ_of_le hk
  refine (entry_congr (snd_pair _ _) (.eqRefl _)).eqTrans ((sequence_decode pairBody a).eqTrans ?_)
  ipra_eval [pairBody,subst_running,subst_letter]

theorem current_at (N : PTm n) (hk : Γ ⊢[PRAAx] le k (fstT e)) :
    Γ ⊢[PRAAx] current (certificate e N) k ≐ running e N k :=
  (congrFst (stored N hk)).eqTrans (fst_pair _ _)

theorem matrix_at (e N : PTm n) :
    Γ ⊢[PRAAx] matrix (certificate e N) ≐ running e N (fstT e) := by
  unfold matrix
  have a : Γ ⊢[PRAAx] fstT (certificate e N) ≐ fstT e := fst_pair _ _
  ipra_rw [a] using [subst_current]
  exact current_at N (le_refl _)

theorem follows (N : PTm n) (h : Γ ⊢[PRAAx] lt k (fstT (certificate e N))) :
    Γ ⊢[PRAAx] transition (certificate e N) k N := by
  have hk : Γ ⊢[PRAAx] lt k (fstT e) := lt_congr (.eqRefl _) (fst_pair _ _) h
  have d : Γ ⊢[PRAAx] step (certificate e N) k ≐ letter e N (succ k) :=
    (congrSnd (stored N (le_of_lt hk))).eqTrans (snd_pair _ _)
  unfold transition
  ipra_rw [d,current_at N hk,current_at N (le_of_lt hk),running_step] using
    [subst_triangular,subst_same,subst_rightMap]
  refine .andI (factor_valid _ _) ?_
  ipra_enter [hi,hj] using [subst_cell,subst_rightMap,subst_running,subst_letter]
  exact .eqRefl _

theorem certified (e N : PTm n) : Γ ⊢[PRAAx] chain (certificate e N) N := by
  refine .andI ?_ ?_
  · ipra_rw [current_at N (zero_le (fstT e)),running_zero] using [subst_triangular]
    exact factor_valid _ _
  · ipra_enter [hk] using [subst_transition,subst_certificate]
    exact follows _ hk

#print axioms matrix_at
#print axioms certified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume
