import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCanonicalPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumThetaCharacteristic

/-! Identify the native canonical phase with the reference
half-period characteristic in the actual principal CM basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiReferenceCharacteristic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean subst_remainder)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open CharacterRootObservation (rootSample)
open TerminalVacuumJacobiCanonicalPhase (canonicalMultiplier multiplier_agrees)
open TerminalVacuumJacobiLatticeLaw (multiplier multiplierIndex characteristic)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)
open TerminalVacuumSignedPhaseMod (phase_congr same_residue)
open TerminalVacuumThetaCharacteristic (bit bit_range bit_natural halfIntegral betaFirst betaSecond barFirst barSecond half_period)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

-- The sign exponent is odd exactly when either lattice coordinate is odd.
def sigmaExponent (u v : ZT n) := u+v+u*v

ipra_subst bit [subst_remainder]

private theorem sign_small (u v a b : PTm n)
    (hu : Γ ⊢[PRAAx] u ≐ a) (hv : Γ ⊢[PRAAx] v ≐ b)
    (reduced : Γ ⊢[PRAAx] bit (ZT.ofNat (a+b+a*b)) ≐ sg (a+b)) :
    Γ ⊢[PRAAx] bit (ZT.ofNat (u+v+u*v)) ≐ sg (u+v) := by
  have lhs : Γ ⊢[PRAAx] bit (ZT.ofNat (u+v+u*v)) ≐ bit (ZT.ofNat (a+b+a*b)) := by
    ipra_congr (bit (ZT.ofNat (var 0+var 1+var 0*var 1)) : PTm 2) with [hu,hv]
      using [subst_bit,ZT.subst_ofNat]
  have rhs : Γ ⊢[PRAAx] sg (a+b) ≐ sg (u+v) :=
    Common.congrSg (congrAdd hu hv).eqSymm
  exact lhs.eqTrans (reduced.eqTrans rhs)

private theorem reduced_sign (a b : ZT n) :
    Γ ⊢[PRAAx] bit (ZT.ofNat (bit a+bit b+bit a*bit b)) ≐ sg (bit a+bit b) := by
  have h₀ := bit_natural (Γ := Γ) zero (zero_lt_succ one)
  have h₁ := bit_natural (Γ := Γ) one (le_refl two)
  have h₃ := (same_residue (Γ := Γ) two (ZT.ofNat (num 3)) (ZT.ofNat one) (ZT.ofNat one)
    Common.one_le_two (by ipra_lc)).eqTrans h₁
  have small (x y z w : PTm n) (hx : Γ ⊢[PRAAx] x+y+x*y ≐ z) (hy : Γ ⊢[PRAAx] x+y ≐ w)
      (e : Γ ⊢[PRAAx] bit (ZT.ofNat z) ≐ sg w) :
      Γ ⊢[PRAAx] bit (ZT.ofNat (x+y+x*y)) ≐ sg (x+y) := by
    have e' : Γ ⊢[PRAAx] bit (ZT.ofNat (x+y+x*y)) ≐ bit (ZT.ofNat z) := by
      ipra_congr (bit (ZT.ofNat (var 0)) : PTm 1) with [hx] using [subst_bit,ZT.subst_ofNat]
    exact e'.eqTrans (e.eqTrans (Common.congrSg hy).eqSymm)
  have h00 := small zero zero zero zero (by ipra_ring) (by ipra_ring) (h₀.eqTrans sg_zero.eqSymm)
  have h01 := small zero one one one (by ipra_ring) (by ipra_ring) (h₁.eqTrans (sg_succ zero).eqSymm)
  have h10 := small one zero one one (by ipra_ring) (by ipra_ring) (h₁.eqTrans (sg_succ zero).eqSymm)
  have h11 := small one one (num 3) two (by ipra_ring) (by ipra_ring) (h₃.eqTrans (sg_succ one).eqSymm)
  refine .orE (bit_range a) ?_ ?_
  · refine .orE (bit_range b).wk ?_ ?_
    · exact sign_small _ _ zero zero Prf.hyp0.wk Prf.hyp0 h00.wk.wk
    · exact sign_small _ _ zero one Prf.hyp0.wk Prf.hyp0 h01.wk.wk
  · refine .orE (bit_range b).wk ?_ ?_
    · exact sign_small _ _ one zero Prf.hyp0.wk Prf.hyp0 h10.wk.wk
    · exact sign_small _ _ one one Prf.hyp0.wk Prf.hyp0 h11.wk.wk

/-- This exponent gives exactly the lattice sigma sign computed
from membership of the half-vector. -/
theorem sigma_sign_parity (u v : ZT n) :
    Γ ⊢[PRAAx] bit (sigmaExponent u v) ≐ sg (bit u+bit v) := by
  let x := bit u
  let y := bit v
  let a := quotient u two
  let b := quotient v two
  let k := a*(ZT.ofNat one+ZT.ofNat y)+b*(ZT.ofNat one+ZT.ofNat x)+ZT.ofNat two*a*b
  let t := ZT.ofNat (x+y+x*y)
  have ea := ZT.toZ_eq (euclidean u two (Γ := Γ) Common.one_le_two).andE₁
  have eb := ZT.toZ_eq (euclidean v two (Γ := Γ) Common.one_le_two).andE₁
  have e : Γ ⊢[PRAAx] ZT.eq (sigmaExponent u v-t) (ZT.ofNat two*k) := by
    apply ZT.derive
    change ZT.toZ Γ u = ZT.toZ Γ (ZT.ofNat two*quotient u two+ZT.ofNat (bit u)) at ea
    change ZT.toZ Γ v = ZT.toZ Γ (ZT.ofNat two*quotient v two+ZT.ofNat (bit v)) at eb
    simp only [sigmaExponent,t,k,x,y,a,b,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat] at ea eb ⊢
    ipra_simps
    rw [ea,eb]
    ring
  exact (same_residue two (sigmaExponent u v) t k Common.one_le_two e).eqTrans (reduced_sign u v)

def referenceIndex (N : PTm n) (a b A B u v : ZT n) :=
  ZT.ofNat (num 8*N)*(ZT.ofNat N*(sigmaExponent u v-pairing A B u v)-pairing a b u v)

def referenceMultiplier (p N : PTm n) (a b A B u v : ZT n) :=
  rootSample p (phaseOrder N) (remainder (referenceIndex N a b A B u v) (phaseOrder N))

/-- Any allowed reference half-period representative gives the same
phase, including the signed coordinate pairing at the evaluation point. -/
theorem reference_agrees (d p N : PTm n) (a b A B u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (noBeta : Γ ⊢[PRAAx] neg (halfIntegral (betaFirst d B) (betaSecond A B)))
    (noBar : Γ ⊢[PRAAx] neg (halfIntegral (barFirst d A B) (barSecond A))) :
    Γ ⊢[PRAAx] referenceMultiplier p N a b A B u v ≐ canonicalMultiplier d p N a b u v := by
  let qA := quotient A two
  let qB := quotient B two
  let k := -(qA*v)+qB*u
  have char := half_period d A B noBeta noBar
  have ea := ZT.toZ_eq (euclidean A two (Γ := Γ) Common.one_le_two).andE₁
  have eb := ZT.toZ_eq (euclidean B two (Γ := Γ) Common.one_le_two).andE₁
  have ra := natEq char.andE₁
  have rb := natEq char.andE₂
  simp only [bit] at ra rb
  have turns : Γ ⊢[PRAAx] ZT.eq (referenceIndex N a b A B u v-multiplierIndex N a b u v)
      (ZT.ofNat (phaseOrder N)*k) := by
    ipra_lc [k,qA,qB,referenceIndex,multiplierIndex,phaseOrder,sigmaExponent,characteristic,pairing]
      -8*(𝔞 N)^2*(ZT.toZ Γ v)*(ea+ra)+8*(𝔞 N)^2*(ZT.toZ Γ u)*(eb+rb)
  exact (phase_congr p (phaseOrder N) _ _ k (order_positive N hN) turns).eqTrans
    (multiplier_agrees d p N a b u v hN)

#print axioms sigma_sign_parity
#print axioms reference_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiReferenceCharacteristic
