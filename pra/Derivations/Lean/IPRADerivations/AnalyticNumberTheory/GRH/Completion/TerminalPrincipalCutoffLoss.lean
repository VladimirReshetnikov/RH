import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalCutoffPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin

/-! # Paying for primes close to the far cutoff

Compare the lift count times the remaining distance and raw slots
with the loss for all places. The test includes both special residue
classes and also pays for ordinary primes close enough to N. -/

set_option autoImplicit false
set_option maxHeartbeats 2950000
set_option maxRecDepth 32100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra

open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid)
open TerminalOriginalPrimeLoss (liftMultiplier)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_of_special (p N m c f t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (slots : Γ ⊢[PRAAx] le c f)
    (special : Γ ⊢[PRAAx] (rem (pred p) m ≐ zero) ⋎ (rem (succ p) m ≐ zero)) :
    Γ ⊢[PRAAx] le (m*monus N p*c) (N*(t*t)*f*liftMultiplier m p) := by
  ipra_rw [special_lifts m p special]
  have sq := Common.one_le_mul _ _ ht ht
  ipra_le 𝔞 (m*c)*sl (Common.monus_le_self N p) + 𝔞 (m*N)*sl slots + 𝔞 (N*f*m)*sl sq

theorem pay_cutoff_exact (z : SourceData) (p y c : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (near : Γ ⊢[PRAAx] le
      (scalarAt z.lifts y*monus (scalarAt z.far y) p*c*
        (scalarAt z.baseLogDen y*scalarAt z.baseLogDen y))
      (scalarAt z.far y*scalarAt z.placeCount y*(scalarAt z.baseLogNum y*scalarAt z.baseLogNum y)*
        liftMultiplier (scalarAt z.lifts y) p)) :
    Γ ⊢[PRAAx] le
      (scalarAt z.lifts y*inst2 (principal z) p y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y))
      (inst2 z.signed.neg p y) := by
  ipra_cases (small_or_zero z p y ok hp) as [chosen,off] with [ok,hp,hq,read,near]
  · let N := scalarAt z.far y
    let a := scalarAt z.near y*scalarAt z.base y
    let m := scalarAt z.lifts y
    let Z := scalarAt z.baseLogDen y
    have pos := le_trans Common.one_le_two hp.andE₁
    have high := cutoff_principal z p y c ok hp.andE₁ hq read
    have low := small_loss z p y pos chosen
    unfold valid at ok
    have hN := le_trans ok.andE₂.andE₁ ok.andE₂.andE₂.andE₁
    apply Common.mul_cancel_le (Common.one_le_mul _ _ pos hN)
    ipra_le [N,a,m,Z] 𝔞 (m*Z*Z)*sl high + 𝔞 (num 4*fact N*a)*sl near with 𝔞 N*natEq low
  ipra_rw [off.andE₁]
  ipra_le!

theorem cutoff_with_logs (p N m c f t Z L : PTm n)
    (logs : Γ ⊢[PRAAx] le (t*Z) L)
    (near : Γ ⊢[PRAAx] le (m*monus N p*c) (N*(t*t)*f*liftMultiplier m p)) :
    Γ ⊢[PRAAx] le (m*monus N p*c*(Z*Z)) (N*f*(L*L)*liftMultiplier m p) := by
  ipra_le 𝔞 (Z*Z)*sl near + 𝔞 (N*f*liftMultiplier m p)*sl (Common.mul_le_mul logs logs)

theorem pay_cutoff (z : SourceData) (p y c t : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (logs : Γ ⊢[PRAAx] le (t*scalarAt z.baseLogDen y) (scalarAt z.baseLogNum y))
    (near : Γ ⊢[PRAAx] le (scalarAt z.lifts y*monus (scalarAt z.far y) p*c)
      (scalarAt z.far y*(t*t)*scalarAt z.placeCount y*liftMultiplier (scalarAt z.lifts y) p)) :
    Γ ⊢[PRAAx] le
      (scalarAt z.lifts y*inst2 (principal z) p y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y))
      (inst2 z.signed.neg p y) :=
  pay_cutoff_exact z p y c ok hp hq read (cutoff_with_logs _ _ _ _ _ _ _ _ logs near)

#print axioms cutoff_of_special
#print axioms pay_cutoff_exact
#print axioms cutoff_with_logs
#print axioms pay_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
