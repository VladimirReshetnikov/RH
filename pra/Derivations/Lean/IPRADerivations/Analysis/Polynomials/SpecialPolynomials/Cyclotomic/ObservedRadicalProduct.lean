import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProductClock
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadical

/-! # Multiplying two sampled powers of an approximate radical

The extension exponents add. At or above the degree, one factor
of the defining radicand must also multiply the base remainder. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues (label subst_label)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power subst_power bounded_product_one)
open GaussianRationalRoundedPower (product_below_degree product_past_degree)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open TerminalVacuumCyclotomicCompactTrace (compactTerm subst_compactTerm)
open TerminalVacuumCyclotomicMultiplication (observation)
open TerminalVacuumCyclotomicPowers (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P A p j Q u v s b c : PTm n}

def sample (N P A p j Q u b : PTm n) :=
  qmul (power (root N P A p j Q) u) (compactTerm p P b j)

def reduced (P b c : PTm n) :=
  let h := phi P
  productRemainder (cyclotomicRow P) (basis h b) (basis h c) h

def wrapped (P A b c : PTm n) :=
  productRemainder (cyclotomicRow P) A (reduced P b c) (phi P)

def readout (N P A p j Q s G : PTm n) :=
  qmul (power (root N P A p j Q) s) (observation G (phi P) p P (label P j))

def errorCap (N P A : PTm n) := powerCap N P A * (cap*cap + radius P A + one)

ipra_subst sample [subst_qmul,subst_power,subst_root,subst_compactTerm]
ipra_subst reduced [subst_productRemainder,subst_basis,subst_cyclotomicRow,phi]
ipra_subst wrapped [subst_productRemainder,subst_reduced,subst_cyclotomicRow,phi]
ipra_subst readout [subst_qmul,subst_power,subst_root,subst_observation,subst_label,phi]
ipra_subst errorCap [subst_powerCap,subst_radius,cap,pw,PTm.subst_num]

theorem sample_bounded (A p b : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hj : Γ ⊢[PRAAx] lt j (phi P)) (hu : Γ ⊢[PRAAx] lt u N) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (sample N P A p j Q u b) (powerCap N P A * cap) one :=
  bounded_product_one (root_power A p hP hj hu hQ) (compact_bound p b j hP)

theorem reduced_product (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (hb : Γ ⊢[PRAAx] lt b (phi P)) (hc : Γ ⊢[PRAAx] lt c (phi P))
    (hs : Γ ⊢[PRAAx] lt (u+v) N) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (productClock P A Q) p) :
    Γ ⊢[PRAAx] distanceBounded (readout N P A p j Q (u+v) (reduced P b c))
      (qmul (sample N P A p j Q u b) (sample N P A p j Q v c)) (errorCap N P A) Q := by
  have clock := product_clock hb hc hp
  have d := basis_product hP hj hb hc hQ clock.andE₁
  exact product_below_degree cap (radius P A) hQ (root_power A p hP hj hs hQ) d

theorem wrapped_product (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (hb : Γ ⊢[PRAAx] lt b (phi P)) (hc : Γ ⊢[PRAAx] lt c (phi P))
    (e : Γ ⊢[PRAAx] u+v ≐ s+N) (hs : Γ ⊢[PRAAx] lt s N) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (productClock P A Q) p) :
    Γ ⊢[PRAAx] distanceBounded (readout N P A p j Q s (wrapped P A b c))
      (qmul (sample N P A p j Q u b) (sample N P A p j Q v c)) (errorCap N P A) Q := by
  have clock := product_clock hb hc hp
  have d := basis_product hP hj hb hc hQ clock.andE₁
  have z := observation_product A (reduced P b c) hP hj hQ clock.andE₂
  have hN := le_trans (Common.one_le_succ s) hs
  exact product_past_degree hQ e (root_power A p hP hj hs hQ)
    (compact_bound p b j hP) (compact_bound p c j hP) (observation_radius A p hP hj)
    (root_residual P A p j hN hQ) d z

#print axioms subst_sample
#print axioms subst_reduced
#print axioms subst_wrapped
#print axioms subst_readout
#print axioms subst_errorCap
#print axioms sample_bounded
#print axioms reduced_product
#print axioms wrapped_product

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
