import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDenominator

/-! The order at a class is the diagonal count with inverse witnesses.
Use its reciprocal with a common denominator given by the product
over the retained classes. This gives the price certificate for the
neighbor atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open SpreadNeighborDenominator (priced factor positive amount amount_at at_class)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p i : PTm n}

def orderAt (s e p i : PTm n) :=
  let k := classRank s e p i
  isoCount s e p k p k

def data (s e p : PTm n) := pairT (pairT s e) p

def orderTable : PTm 2 :=
  let b := fstT (var 1)
  orderAt (fstT b) (sndT b) (sndT (var 1)) (var 0)

def common (s e p : PTm n) :=
  ap2 (prodF orderTable) (classCount s e p) (data s e p)

def commonTable : PTm 1 :=
  let b := fstT (var 0)
  common (fstT b) (sndT b) (sndT (var 0))

def weights : PTm 2 := amount orderTable commonTable

def mass (s e p : PTm n) := ap2 (sumF weights) (classCount s e p) (data s e p)

ipra_subst orderAt [subst_isoCount,subst_classRank]
ipra_subst data
ipra_subst common [subst_classCount,subst_data]
ipra_subst mass [subst_classCount,subst_data]

theorem order_at (s e p i : PTm n) :
    Γ ⊢[PRAAx] inst2 orderTable i (data s e p) ≐ orderAt s e p i := by
  ipra_eval [orderTable,data,subst_orderAt]

theorem common_at (s e p : PTm n) :
    Γ ⊢[PRAAx] inst1 commonTable (data s e p) ≐ common s e p := by
  change Γ ⊢[PRAAx] Syn.subst ![data s e p] commonTable ≐ _
  simp only [commonTable,data,subst_common,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_common]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem order_positive (h : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] le one (inst2 orderTable i (data s e p)) :=
  le_congr (.eqRefl _) (order_at _ _ _ _).eqSymm
    (related_self s e hp (class_kept s e h).andE₁)

theorem common_positive : Γ ⊢[PRAAx] le one (common s e p) := by
  apply prod_one_le_bounded
  ipra_enter [hi] with [hp] using [subst_prime,subst_classCount,subst_data]
  exact order_positive _ _ hp hi

theorem class_prices :
    Γ ⊢[PRAAx] priced orderTable weights (classCount s e p) (common s e p) (data s e p) := by
  ipra_enter [hi] with [hp] using [subst_prime,subst_classCount,subst_data,subst_common]
  have t := order_positive _ _ hp hi
  have r := factor _ _ hi t
  unfold weights
  rw [amount_at]
  ipra_rw [common_at]
  exact .andI t ((mul_comm _ _).eqTrans (eq_of_dvd' (Common.pos_of_one_le t) r).eqSymm)

theorem weight_exact (h : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] inst2 weights i (data s e p) * orderAt s e p i ≐ common s e p :=
  (congrMul (.eqRefl _) (order_at _ _ _ _).eqSymm).eqTrans
    (at_class (class_prices s e hp) h).andE₂

theorem weight_positive (h : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] le one (inst2 weights i (data s e p)) :=
  OrderTactics.one_le_of_mul_left
    (le_congr (.eqRefl _) (weight_exact s e hp h).eqSymm (common_positive s e hp))

theorem mass_lower : Γ ⊢[PRAAx] le (classCount s e p) (mass s e p) := by
  apply le_sum_of_one_le
  ipra_enter [hi] with [hp] using [subst_prime,subst_classCount,subst_data]
  exact weight_positive _ _ hp hi

theorem mass_positive : Γ ⊢[PRAAx] le one (mass s e p) :=
  le_trans (classes_positive s e hp) (mass_lower s e hp)

#print axioms order_at
#print axioms common_at
#print axioms order_positive
#print axioms common_positive
#print axioms class_prices
#print axioms weight_exact
#print axioms weight_positive
#print axioms mass_lower
#print axioms mass_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
