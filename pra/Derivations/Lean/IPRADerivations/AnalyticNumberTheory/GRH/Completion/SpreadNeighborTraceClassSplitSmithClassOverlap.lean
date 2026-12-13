import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassBalance

/-! Comparison of the normalized masses and the class counts
whenever every retained class at the first prime has a match at
the second prime. The matching function is the bounded search. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadResidueInjection (count_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i : PTm n}

def included (s e p q : PTm n) :=
  Fm.all (lt (var 0) (classCount (Syn.shift s) (Syn.shift e) (Syn.shift p)) ⟶
    lt (mate (Syn.shift s) (Syn.shift e) (Syn.shift p) (Syn.shift q) (var 0))
      (classCount (Syn.shift s) (Syn.shift e) (Syn.shift q)))

ipra_subst included [Syn.subst_shift,Syn.shift_subst,subst_mate,subst_classCount]

theorem covered_at (s e : PTm n) (h : Γ ⊢[PRAAx] included s e p q)
    (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] lt (mate s e p q i) (classCount s e q) := by
  ipra_elim h at i with [hi] using [included,subst_mate,subst_classCount]

theorem overlap_le (s e p q : PTm n) :
    Γ ⊢[PRAAx] le (overlap s e p q) (mass s e p * common s e q) := by
  unfold overlap mass
  ipra_sum_lin on (classCount s e p) [_hi] using [subst_classCount,subst_matchData,subst_common,subst_data]
  exact contribution_le _ _ _ _ _

theorem overlap_full (s e : PTm n) (h : Γ ⊢[PRAAx] included s e p q) :
    Γ ⊢[PRAAx] overlap s e p q ≐ mass s e p * common s e q := by
  unfold overlap mass
  ipra_sum_lin on (classCount s e p) [hi] with [h] using [subst_classCount,subst_matchData,
    subst_common,subst_data,subst_included]
  exact contribution_hit _ _ (covered_at _ _ h hi)

def mateF : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  mate (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def mateG : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  mate (fstT a) (sndT a) (sndT b) (fstT b) (var 0)

theorem mateF_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 mateF i (matchData s e p q) ≐ mate s e p q i := by
  ipra_eval [mateF,matchData,subst_mate]

theorem mateG_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 mateG i (matchData s e p q) ≐ mate s e q p i := by
  ipra_eval [mateG,matchData,subst_mate]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem count_mono (h : Γ ⊢[PRAAx] included s e p q) :
    Γ ⊢[PRAAx] le (classCount s e p) (classCount s e q) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower mateF mateG one _ _ (matchData s e p q) zero one ?_)
  ipra_enter [hi] with [hp,hq,h] using [subst_prime,subst_classCount,subst_matchData,subst_included]
  have r := covered_at _ _ h hi
  refine .andI (lt_congr (mateF_at _ _ _ _ _).eqSymm (.eqRefl _) r)
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 mateG (mateF_at _ _ _ _ _) (.eqRefl _)).eqTrans
    ((mateG_at _ _ _ _ _).eqTrans (mate_cancel _ _ hp hq hi r))

theorem mass_mono (h : Γ ⊢[PRAAx] included s e p q) :
    Γ ⊢[PRAAx] le (mass s e p * common s e q) (mass s e q * common s e p) :=
  le_congr ((overlap_balance s e hp hq).eqSymm.eqTrans (overlap_full s e h))
    (.eqRefl _) (overlap_le s e q p)

theorem mass_eq (h : Γ ⊢[PRAAx] included s e p q) (g : Γ ⊢[PRAAx] included s e q p) :
    Γ ⊢[PRAAx] mass s e p * common s e q ≐ mass s e q * common s e p :=
  le_antisymm (mass_mono s e hp hq h) (mass_mono s e hq hp g)

#print axioms covered_at
#print axioms overlap_le
#print axioms overlap_full
#print axioms mateF_at
#print axioms mateG_at
#print axioms count_mono
#print axioms mass_mono
#print axioms mass_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
