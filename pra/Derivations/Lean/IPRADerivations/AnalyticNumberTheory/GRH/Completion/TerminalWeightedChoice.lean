import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneLift

/-! Keep arbitrary local bases wherever the common selected-column
shift is too strong. At primes marked by a nonzero bit use the
standard basis and the polynomial test. Both branches use the
same corrected action and the same signed fee tables. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPair

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (select select_zero select_one subst_select)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeUntwisted (isOne)
open TerminalStandardBasis (localAt subst_localAt)
open TerminalTraceGenerator (regular subst_element)
open TerminalTraceGram (Data)
open TerminalTraceOne (packet subst_packet acts_as_one)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data 1)

def basis (mask B : PTm 2) :=
  select (eqb mask zero) (unit (scalarAt a.degree (var 1))) B

theorem basis_at (mask B : PTm 2) (p x : PTm n) :
    inst2 (basis a mask B) p x =
      select (eqb (inst2 mask p x) zero) (unit (scalarAt a.degree x)) (inst2 B p x) := by
  simp only [inst2,basis,subst_select,subst_unit,subst_scalarAt,subst_eqb,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem units_at (r : PTm 1) (x : PTm n)
    (g : a.gamma = packet a.degree) (v : a.volume = packet a.degree)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] regular (scalarAt a.generator x) (scalarAt a.degree x)) :
    let c := atInput (a.field r) x
    Γ ⊢[PRAAx] isOne c.F c.G (scalarAt a.degree x) ⋏ isOne c.F c.Z (scalarAt a.degree x) := by
  intro c
  have e := acts_as_one c.F (scalarAt a.generator x) (scalarAt a.degree x) hm rank
  have h₁ : c.G = TerminalCrossScalar.rows
      (TerminalTraceGenerator.element (scalarAt a.generator x) (scalarAt a.degree x)
        (packet (scalarAt a.degree x))) (scalarAt a.degree x) := by
    simp only [c,atInput,TerminalCorrectedGram.Data.G,Data.field,g,scalarAt,subst_element,subst_packet]
  have h₂ : c.Z = c.G := by
    simp only [c,atInput,TerminalCorrectedGram.Data.G,TerminalCorrectedGram.Data.Z,Data.field,g,v]
  rw [h₂,h₁]
  exact .andI e e

variable (s : SourceData) (P τ h r : PTm 1) (G V : ZB) (mask B : PTm 2) (δ : ZB)

def support (p x : PTm n) :=
  let c := a.field r
  let w := inst2 mask p x
  (w ≐ zero ⟶ localAt s P τ h r (c.auxiliary r) G V (c.A r) c.degree p x (inst2 B p x)) ⋏
    (neg (w ≐ zero) ⟶ tested s P τ h r (c.auxiliary r) G V p x (atInput c x) (δ.val p x))

theorem choose (p x : PTm n) (g : a.gamma = packet a.degree) (v : a.volume = packet a.degree)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (rank : Γ ⊢[PRAAx] regular (scalarAt a.generator x) (scalarAt a.degree x))
    (src : Γ ⊢[PRAAx] support a s P τ h r G V mask B δ p x) :
    let c := a.field r
    Γ ⊢[PRAAx] localAt s P τ h r (c.auxiliary r) G V (c.A r) c.degree p x (inst2 (basis a mask B) p x) := by
  intro c
  have units := units_at a r x g v hm rank
  rw [basis_at]
  ipra_rcases eq_or_ne (inst2 mask p x) zero as off | marked with *
  · ipra_rw [select_one _ _ _ (eqb_of_eq off)] using [subst_localAt]
    exact src.andE₁.impE off
  · ipra_rw [select_zero _ _ _ (eqb_of_ne marked)] using [subst_localAt]
    exact at_prime s P τ h r G V c p x (δ.val p x) hp hm hr
      units.andE₁ units.andE₂ (src.andE₂.impE marked)

#print axioms units_at
#print axioms choose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPair
