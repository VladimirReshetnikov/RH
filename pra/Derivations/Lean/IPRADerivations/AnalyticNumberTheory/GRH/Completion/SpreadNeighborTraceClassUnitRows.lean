import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitProduct

/-! Read the natural components of the signed convolution. At the
full conductor the two components are exactly the Möbius parts
of the primitive residue trace, before normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open DirichletLeibniz (cv_at)
open TerminalVacuumRamanujanTrace (part part_at partBody mobius contribution)
open JacobiCoprimeMobius (positiveMobius negativeMobius coefficient)

def side (sign : Bool) : PTm 2 :=
  if sign then (ConvolutionSigned.weight muBody countBody).pos else (ConvolutionSigned.weight muBody countBody).neg

def mu (sign : Bool) (q d : PTm n) :=
  if sign then muP (succ q) d else muN (succ q) d

def term (sign : Bool) (m q k d : PTm n) :=
  sg d*eqb (rem m d) zero*mu sign q d*amount (quo m d) k

def component (sign : Bool) (m q k : PTm n) :=
  ap2 (sumF (side sign)) (succ m) (pairT m (pairT (succ q) k))

theorem subst_mu {r : ℕ} (σ : Fin n → PTm r) (sign : Bool) (q d : PTm n) :
    Syn.subst σ (mu sign q d) = mu sign (Syn.subst σ q) (Syn.subst σ d) := by
  cases sign <;> simp [mu]
ipra_subst term [sg,subst_mu,subst_amount]
ipra_subst component

theorem side_at (sign : Bool) (m q k d : PTm n) :
    Γ ⊢[PRAAx] inst2 (side sign) d (pairT m (pairT (succ q) k)) ≐ term sign m q k d := by
  let y := pairT (succ q) k
  have c : Γ ⊢[PRAAx] inst2 countBody.pos (quo m d) y ≐ amount (quo m d) k := by
    rw [show inst2 countBody.pos (quo m d) y = amount (quo m d) (sndT y) from
      congrArg ZT.pos (count_read _ _)]
    unfold y
    ipra_rw [snd_pair] using [subst_amount]
  have z : Γ ⊢[PRAAx] inst2 countBody.neg (quo m d) y ≐ zero := by
    rw [show inst2 countBody.neg (quo m d) y = zero from congrArg ZT.neg (count_read _ _)]
    exact .eqRefl _
  have h : Γ ⊢[PRAAx] inst2 muBody.pos d y ≐ muP (succ q) d := by
    rw [show inst2 muBody.pos d y = muP (fstT y) d from congrArg ZT.pos (mu_read _ _)]
    unfold y
    ipra_rw [fst_pair] using [Mobius.muP,Mobius.sq,Mobius.om]
  have r : Γ ⊢[PRAAx] inst2 muBody.neg d y ≐ muN (succ q) d := by
    rw [show inst2 muBody.neg d y = muN (fstT y) d from congrArg ZT.neg (mu_read _ _)]
    unfold y
    ipra_rw [fst_pair] using [Mobius.muN,Mobius.sq,Mobius.om]
  cases sign
  · simp only [side,ConvolutionSigned.weight,term,mu,Bool.false_eq_true,↓reduceIte]
    rw [inst2_addBody]
    ipra_rw [cv_at,cv_at,c,z,r]
    ipra_ring
  · simp only [side,ConvolutionSigned.weight,term,mu,↓reduceIte]
    rw [inst2_addBody]
    ipra_rw [cv_at,cv_at,c,z,h]
    ipra_ring

theorem component_part (sign : Bool) (q k : PTm n) :
    Γ ⊢[PRAAx] component sign q q k ≐ part sign q k := by
  unfold component part
  apply sum_congr_bounded
  ipra_enter [_hd] using [PTm.subst_succ]
  refine (side_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (part_at _ _ _ _).eqSymm)
  cases sign <;> simp [term,mu,contribution,coefficient,mobius,positiveMobius,negativeMobius,inst2] <;>
    exact .eqRefl _

theorem total_read (m q k : PTm n) :
    total m q k = signed (component true m q k) (component false m q k) := rfl

theorem total_parts (q k : PTm n) :
    Γ ⊢[PRAAx] total q q k ≐ signed (part true q k) (part false q k) :=
  signed_congr_parts (component_part true q k) (component_part false q k)

#print axioms total_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
