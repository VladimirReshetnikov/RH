import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceLog

/-! Store the negatives of the gain exponents in the signed place
table. Zero padding up to a larger denominator cutoff adds no
horizon requirement, including at primes larger than the gain range. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Signum (sg sg_zero)
open RationalPrimeProductHeight (signedCap)
open TerminalPlaceLog (ready support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (a : ZB) (N i x : PTm n) :=
  let keep := sg (monus N i)
  pairT (keep*inst2 a.neg i x) (keep*inst2 a.pos i x)

def body (a : ZB) : PTm 2 := row a (fstT (var 1)) (var 0) (sndT (var 1))
def table (a : ZB) (N C x : PTm n) := sequence (body a) C (pairT N x)
ipra_subst row [sg]
ipra_subst table

theorem lookup (a : ZB) (N C i x : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] entry (table a N C x) i ≐ row a N i x := by
  refine (sequence_decode (body a) hi).eqTrans ?_
  ipra_congr (row a (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair N x,.eqRefl i,snd_pair N x] using [body,inst2,subst_row]

theorem initial (a : ZB) (N C i x : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] le N C) :
    let e := signedCap (table a N C x) i
    Γ ⊢[PRAAx] e.pos ≐ inst2 a.neg i x ⋏ e.neg ≐ inst2 a.pos i x := by
  intro e
  have bit := Common.sg_of_one_le (Common.one_le_monus_of_lt i N hi)
  have r := lookup a N C i x (le_trans hi h)
  exact .andI (r.fstE.eqTrans ((congrMul bit (.eqRefl _)).eqTrans (one_mul _)))
    (r.sndE.eqTrans ((congrMul bit (.eqRefl _)).eqTrans (one_mul _)))

theorem padding (a : ZB) (N C i x : PTm n) (hi : Γ ⊢[PRAAx] lt i C)
    (h : Γ ⊢[PRAAx] le N i) :
    let e := signedCap (table a N C x) i
    Γ ⊢[PRAAx] e.pos ≐ zero ⋏ e.neg ≐ zero := by
  intro e
  have bit := (Common.congrSg h).eqTrans sg_zero
  have r := lookup a N C i x hi
  exact .andI (r.fstE.eqTrans (mul_eq_zero_of_left bit)) (r.sndE.eqTrans (mul_eq_zero_of_left bit))

theorem horizon (a : ZB) (N C x M L : PTm n) (h : Γ ⊢[PRAAx] le (M*N) L) :
    Γ ⊢[PRAAx] support (table a N C x) C M L := by
  unfold support ready
  ipra_enter [hi,_hp,he] with [h] using [subst_table]
  ipra_scope i sh Δ shifting [N,C,x,M,L]
  ipra_cases (lt_or_le i N') as [below,above] with [hi,h,he]
  · exact le_trans (mul_le_mul_left M' (le_congr (by ipra_ring) (.eqRefl _) below)) h
  · have hz := padding a N' C' i x' hi above
    exact lt_zero_absurd _ (le_congr (.eqRefl _)
      ((congrAdd hz.andE₁ hz.andE₂).eqTrans (zero_add _)) he)

#print axioms initial
#print axioms horizon

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable
