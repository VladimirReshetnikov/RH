import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvolutionSigned
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusMult
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRamanujanCells

/-! The arithmetic trace from the primitive-root observations is
the Dirichlet convolution of Möbius and the function t ↦ t[t∣k].
Keep the prime cutoff fixed independently of the convolution argument
so coprime products can be evaluated without changing summands. -/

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
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open DivisorFactor (on_coprime_divisor_pairs)
open ConvolutionSigned (convolution_product)

theorem divides_pair (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) (hk : Γ ⊢[PRAAx] dvd a k) (hl : Γ ⊢[PRAAx] dvd b k) :
    Γ ⊢[PRAAx] dvd (a*b) k := by
  have u := Common.pos_of_one_le ha
  have v := Common.pos_of_one_le hb
  have r := eq_of_dvd' u hk
  have t := gauss v (gcd_comm_one v hc) (dvd_congr r hl)
  exact dvd_of_eq' (Common.pos_of_one_le (Common.one_le_mul _ _ ha hb))
    (r.eqTrans ((congrMul (.eqRefl _) (eq_of_dvd' v t)).eqTrans (mul_assoc _ _ _).eqSymm))

theorem divisor_test (k : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] eqb (rem k (a*b)) zero ≐ eqb (rem k a) zero * eqb (rem k b) zero := by
  ipra_rcases eq_or_ne (rem k (a*b)) zero as h | h with [ha,hb,hc]
  · have r := eq_of_dvd' (Common.pos_of_one_le (Common.one_le_mul _ _ ha hb)) h
    have u := dvd_of_eq' (Common.pos_of_one_le ha) (r.eqTrans (mul_assoc _ _ _))
    have v := dvd_of_eq' (Common.pos_of_one_le hb) (r.eqTrans
      ((congrMul (mul_comm a b) (.eqRefl _)).eqTrans (mul_assoc _ _ _)))
    ipra_rw! [eqb_of_eq h,eqb_of_eq u,eqb_of_eq v,one_mul]
  ipra_rcases eq_or_ne (rem k a) zero as u | u with [h,ha,hb,hc]
  · have v : _ ⊢[PRAAx] neg (rem k b ≐ zero) :=
      .impI (h.wk.impE (divides_pair ha.wk hb.wk hc.wk u.wk Prf.hyp0))
    ipra_rw! [eqb_of_ne h,eqb_of_ne v,mul_zero]
  ipra_rw! [eqb_of_ne h,eqb_of_ne u,zero_mul]

theorem amount_product (k : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] amount (a*b) k ≐ amount a k * amount b k := by
  unfold amount
  ipra_rw [divisor_test k ha hb hc]
  ipra_ring

def muBody : ZB := ⟨muP (fstT (var 1)) (var 0),muN (fstT (var 1)) (var 0)⟩
def countBody : ZB := ZB.ofNat (amount (var 0) (sndT (var 1)))
def raw (m q k : PTm n) := convolution muBody countBody m (pairT (succ q) k)
def coded (z : ZT n) := signed z.pos z.neg
def total (m q k : PTm n) := coded (raw m q k)

ipra_subst total [coded,raw,convolution,ZB.sum,subst_signed]

theorem mu_read (d y : PTm n) :
    muBody.val d y = ⟨muP (fstT y) d,muN (fstT y) d⟩ := by
  simp [muBody,ZB.val,inst2]

theorem count_read (d y : PTm n) :
    countBody.val d y = ZT.ofNat (amount d (sndT y)) := by
  simp [countBody,ZB.val,ZT.ofNat,ZB.ofNat,inst2,subst_amount]

theorem mu_rule (y : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (muBody.val (a*b) y) (muBody.val a y * muBody.val b y) := by
  rw [mu_read,mu_read,mu_read]
  have h := MobiusMult.mu_mul (Common.pos_of_one_le ha) (Common.pos_of_one_le hb) hc (fstT y)
  apply ZT.derive
  rw [ZT.toZ_mul]
  simp only [ZT.toZ]
  rw [natEq h.andE₁,natEq h.andE₂]
  simp only [IPRA.Q.mk_mul,IPRA.Q.mk_add,map_add,map_mul]
  ring

theorem count_rule (y : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (countBody.val (a*b) y) (countBody.val a y * countBody.val b y) := by
  rw [count_read,count_read,count_read]
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (amount_product (sndT y) ha hb hc),
    IPRA.Q.mk_mul,map_mul]

theorem coded_eq {z z' : ZT n} (h : Γ ⊢[PRAAx] ZT.eq z z') :
    Γ ⊢[PRAAx] coded z ≐ coded z' := by
  apply signed_congr
  ipra_lc [ZT.toZ] ZT.toZ_eq h

theorem total_product (q k : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] total (a*b) q k ≐ GaussianRationalHorner.qmul (total a q k) (total b q k) := by
  have h := convolution_product muBody countBody (y := pairT (succ q) k) ha hb hc
    (on_coprime_divisor_pairs ha hb hc (mu_rule _))
    (on_coprime_divisor_pairs ha hb hc (count_rule _))
  exact (coded_eq h).eqTrans (signed_mul _ _ _ _).eqSymm

#print axioms total_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
