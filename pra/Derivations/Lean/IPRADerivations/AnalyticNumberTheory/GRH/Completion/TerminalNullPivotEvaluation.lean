import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialDegree

/-! Evaluate the row combination by genuine products of powers in the monic quotient. Each weight is computed from the corresponding column of the integer table. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open SourceCoefficientReductionCertificate (pivotIdentity subst_pivotIdentity)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evalData (p F S H J b v A B N : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H))
    (pairT (pairT J (pairT b v)) (pairT A (pairT B N)))
ipra_subst evalData

def evalWeight : PTm 2 :=
  let u := fstT (var 1)
  let r := sndT (sndT (var 1))
  comboCoefficient (pw (fstT (fstT u)) (succ (sndT (sndT u)))) (fstT r) (fstT (sndT r))
    (sndT (sndT r)) (var 0)

def evalPower : PTm 2 :=
  let u := fstT (var 1)
  let a := fstT u
  let c := sndT u
  let d := fstT (sndT (var 1))
  degreeProduct (fstT a) (sndT a) (fstT c) (sndT c) (fstT d) (fstT (sndT d))
    (sndT (sndT d)) (var 0)

def evaluateRows (p F S H J b v A B N L : PTm n) :=
  weightedVector evalWeight evalPower (pw p (succ H)) F L (evalData p F S H J b v A B N)
ipra_subst evaluateRows

theorem eval_weight (p F S H J b v A B N j : PTm n) :
    Γ ⊢[PRAAx] inst2 evalWeight j (evalData p F S H J b v A B N) ≐
      comboCoefficient (pw p (succ H)) A B N j := by
  ipra_eval [evalWeight,evalData,subst_comboCoefficient]

theorem eval_power (p F S H J b v A B N j : PTm n) :
    Γ ⊢[PRAAx] inst2 evalPower j (evalData p F S H J b v A B N) ≐
      degreeProduct p F S H J b v j := by
  ipra_eval [evalPower,evalData,subst_degreeProduct]

theorem eval_spaced (p F S H J b v A B N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le L (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J*L) F) :
    Γ ⊢[PRAAx] spaced evalPower F (pw p J) L (evalData p F S H J b v A B N) := by
  unfold spaced
  ipra_enter [hj] with [hp,hb,hl,fit] using [subst_prime,subst_evalData]
  ipra_scope j sh Δ shifting [p,F,S,H,J,b,v,A,B,N]
  have read := degree_exponent p' J' b' v' j hb (lt_of_lt_of_le hj hl)
  have less := lt_of_lt_of_le (Order.mul_lt_mul_left (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hj) fit
  have low := lt_congr read.eqSymm (.eqRefl _) less
  exact (eval_power p' F' S' H' J' b' v' A' B' N' j).eqTrans
    ((kronecker_product p' F' S' H' J' b' _ v' hp low).eqTrans (monomial_congr F' read))

theorem eval_pivot (p F S H J b v A B P N L i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le L (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J*L) F)
    (table : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hi : Γ ⊢[PRAAx] lt i N) (live : Γ ⊢[PRAAx] neg (rem (entry A i) (pw p (succ H)) ≐ zero)) :
    let e := pw p J * entry P (lastResidue (pw p (succ H)) A N)
    let Y := evaluateRows p F S H J b v A B N L
    Γ ⊢[PRAAx] lt e F ⋏ neg (rem (entry Y e) (pw p (succ H)) ≐ zero) := by
  have h := le_trans Common.one_le_two hp.andE₁
  exact spaced_pivot evalWeight evalPower _ _ _ _ _ A B P N i (pw_one_le h _) (pw_one_le h _) fit
    (eval_spaced _ _ _ _ _ _ _ _ _ _ _ hp hb hl fit) table hi live (eval_weight _ _ _ _ _ _ _ _ _ _ _)

#print axioms eval_weight
#print axioms eval_power
#print axioms eval_spaced
#print axioms eval_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
