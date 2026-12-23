import IPRADerivations.Algebra.FiniteFields.Words.PowerReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidues

/-! # A vector of pairwise distinct primitive powers

Use the increasing list of reduced residue labels to select powers
strictly before the first return of a nonzero field element. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (member order power subst_power valid)
open ReducedResidues (label subst_label below increasing)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z D i j : PTm n}

def point (p d H z D i : PTm n) := power p d H z (label D i)
ipra_subst point [subst_power,subst_label]

def args (p d H z D : PTm n) := pairT (pairT p d) (pairT H (pairT z D))
ipra_subst args

def pointBody : PTm 2 :=
  let t : PTm 2 := var 1
  point (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (fstT (sndT (sndT t)))
    (sndT (sndT (sndT t))) (var 0)

def vector (p d H z D : PTm n) := sequence pointBody (phi D) (args p d H z D)
ipra_subst vector [subst_sequence,phi,subst_ap2,subst_args]

theorem entry_point (p d H z : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    Γ ⊢[PRAAx] entry (vector p d H z D) i ≐ point p d H z D i := by
  refine (sequence_decode pointBody hi).eqTrans ?_
  ipra_eval [pointBody,args,subst_point]

theorem entry_lt (h : Γ ⊢[PRAAx] valid p d H) (z : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    Γ ⊢[PRAAx] lt (entry (vector p d H z D) i) (pw p d) :=
  lt_congr (entry_point p d H z hi).eqSymm (.eqRefl _) (WordField.power_lt h z (label D i))

theorem entry_distinct (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] neg (entry (vector p d H z D) j ≐ entry (vector p d H z D) i) := by
  have small := lt_of_lt_of_le hj (le_of_lt hi)
  ipra_rw [entry_point p d H z small,entry_point p d H z hi] using [neg]
  exact WordField.distinct h hz (increasing D j i hj hi)
    (lt_congr (.eqRefl _) ord.eqSymm (below D i hi))

#print axioms entry_point
#print axioms entry_lt
#print axioms entry_distinct

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
