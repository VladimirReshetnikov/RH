import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferentColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLevelColumn
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBranches

/-! # The mixed column on the trace lattice

With P dividing T^l and coprime to the norm D, the mixed test at
modulus P D accepts exactly the columns in the original trace lattice
whose numerator vanishes at the principal level. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (applyDifferent differentArgs different_column rank subst_rank conductorTests splitBit
    splitArgs split_level subst_differentMatrix)
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (principalBit subst_principalBit)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator (subst_selectedArgs)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (powerCondition subst_powerCondition)
open GRH.CyclotomicExactDegree (cyclotomic_degree_phi)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conductor_tests_iff (f g : ZB) (k T l x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (conductorTests f g k T l x) (localConditions f g T (succ k) l x) := by
  have hp := Common.one_le_succ (Γ := Γ) k
  refine .iffAnd ?_ ((ZB.testDiv_join (applyDifferent f) (applyDifferent g)
    (rank k) (rank k) (differentArgs k x) (differentArgs k x) _ hp).iffTrans
      (.iffAnd (different_column f k x _ hp) (different_column g k x _ hp)))
  unfold rank
  ipra_rw [cyclotomic_degree_phi _ hp] using [Fm.iff,subst_powerCondition]
  exact .iffRefl _

def mixedAt (f g : ZB) (k T K x : PTm n) (u v : ZT n) :=
  le one (splitBit f g k T K x ⟨u,v⟩)

def levelAt (f g : ZB) (N T D x : PTm n) (u v : ZT n) :=
  le one (principalBit f g (-ZT.ofNat T) (ZT.ofNat one) ⟨u,v⟩ D N x)

ipra_subst mixedAt [splitBit,subst_principalBit,splitArgs,subst_selectedArgs,subst_rank,
  subst_differentMatrix,ZT.subst_neg,ZT.subst_ofNat]
ipra_subst levelAt [subst_principalBit,ZT.subst_neg,ZT.subst_ofNat]

theorem level_slot (f g : ZB) (T P D l x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one)
    (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (mixedAt f g (pred P) T (P*D) x η.re η.im)
      (localConditions f g T P l x ⋏ levelAt f g (phi P) T D x η.re η.im) := by
  let k := pred P
  have e := Common.pos_of_one_le hp
  have a := split_level f g k T D l x η hd hn ((Gcd.congrGcd e.eqSymm (.eqRefl D)).eqTrans hc)
    (dvd_congr_left e ht)
  ipra_rw [e,pred_succ (pred P)] using [Fm.iff,subst_mixedAt,subst_levelAt,
    subst_localConditions,phi,subst_ap2]
  refine a.iffTrans (.iffAnd (conductor_tests_iff f g k T l x) ?_)
  change Γ ⊢[PRAAx] Fm.iff (levelAt f g (rank k) T D x η.re η.im)
    (levelAt f g (phi (succ k)) T D x η.re η.im)
  unfold rank
  ipra_rw [cyclotomic_degree_phi _ (Common.one_le_succ k)] using [Fm.iff,subst_levelAt]
  exact .iffRefl _

#print axioms conductor_tests_iff
#print axioms level_slot

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
