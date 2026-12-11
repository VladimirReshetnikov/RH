import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiTransformEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtResidueAssociated

/-!
# Refining a slice of the original Jacobi-transform input

Restricting the original input to a CRT coordinate, then restricting the
remaining coordinate at the next prime, gives the same input as a single
restriction to the enlarged processed modulus. Consequently the complete
cofactor energies agree without needing to quantify over new input bodies
inside the induction on prime factors.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageSlice

open_ipra
open JacobiTransformData (coordinates slice slice_at)
open JacobiTransformEnergy (outputEnergy energy_congr_input)
open CrtResidueDecode (decode subst_decode)
open CrtResidueAssociated (decode_assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev nested (H p N a b x : PTm n) := coordinates p N b (coordinates H (p*N) a x)
private abbrev combined (H p N a b x : PTm n) := coordinates (H*p) N (decode H p a b) x

/-- The two ways of refining a CRT slice have the same literal signed input values. -/
theorem slice_assoc_entry (f : ZB) (H p N a b c x : PTm n)
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le two N)
    (hpref : Γ ⊢[PRAAx] gcd H p ≐ one) (hrem : Γ ⊢[PRAAx] gcd p N ≐ one)
    (hcOld : Γ ⊢[PRAAx] gcd H (p*N) ≐ one) (hcNew : Γ ⊢[PRAAx] gcd (H*p) N ≐ one)
    (ha : Γ ⊢[PRAAx] lt a H) (hb : Γ ⊢[PRAAx] lt b p) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] ZT.eq ((slice (slice f)).val c (nested H p N a b x)) ((slice f).val c (combined H p N a b x)) := by
  have first := slice_at (Γ := Γ) (slice f) p N b c (coordinates H (p*N) a x)
  have second := slice_at (Γ := Γ) f H (p*N) a (decode p N b c) x
  have last := slice_at (Γ := Γ) f (H*p) N (decode H p a b) c x
  have same := decode_assoc H p N a b c hH hp hN hpref hrem hcOld hcNew ha hb hc
  have positive := first.andE₁.eqTrans (second.andE₁.eqTrans
    ((congrInst2 f.pos same (.eqRefl x)).eqTrans last.andE₁.eqSymm))
  have negative := first.andE₂.eqTrans (second.andE₂.eqTrans
    ((congrInst2 f.neg same (.eqRefl x)).eqTrans last.andE₂.eqSymm))
  exact congrAdd positive negative.eqSymm

/-- The cofactor energies agree after combining the processed CRT coordinates. -/
theorem slice_assoc_energy (f : ZB) (H p N a b x : PTm n)
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le two N)
    (hpref : Γ ⊢[PRAAx] gcd H p ≐ one) (hrem : Γ ⊢[PRAAx] gcd p N ≐ one)
    (hcOld : Γ ⊢[PRAAx] gcd H (p*N) ≐ one) (hcNew : Γ ⊢[PRAAx] gcd (H*p) N ≐ one)
    (ha : Γ ⊢[PRAAx] lt a H) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] outputEnergy (slice (slice f)) N (nested H p N a b x) ≐
      outputEnergy (slice f) N (combined H p N a b x) := by
  refine energy_congr_input (slice (slice f)) (slice f) N (nested H p N a b x) (combined H p N a b x) ?_
  ipra_enter [hc] with [hH, hp, hN, ha, hb] using [nested, combined, coordinates, ZB.val, ZT.subst, subst_decode]
  let H' := Syn.shift H
  let P := Syn.shift p
  let N' := Syn.shift N
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have hpref' : Δ ⊢[PRAAx] gcd H' P ≐ one :=
    (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop hpref).wk
  have hrem' : Δ ⊢[PRAAx] gcd P N' ≐ one :=
    (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop hrem).wk
  have hcOld' : Δ ⊢[PRAAx] gcd H' (P*N') ≐ one := by
    simpa only [Δ, H', P, N', Syn.shift, PTm.subst_mul] using
      (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop hcOld).wk (ψ := lt (var 0) N')
  have hcNew' : Δ ⊢[PRAAx] gcd (H'*P) N' ≐ one := by
    simpa only [Δ, H', P, N', Syn.shift, PTm.subst_mul] using
      (LeanProofs.IPRA.AnalyticNumberTheory.Euler.shift_cop hcNew).wk (ψ := lt (var 0) N')
  exact slice_assoc_entry f H' P N' (Syn.shift a) (Syn.shift b) (var 0) (Syn.shift x)
    hH hp hN hpref' hrem' hcOld' hcNew' ha hb hc

#print axioms slice_assoc_entry
#print axioms slice_assoc_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageSlice
