import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCyclic

/-! On the standard power basis a pair of single-column membership
proofs suffices for the full signed tests. Neither a rank certificate
nor a separate estimate on the computed inverse is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 155000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (shaped ready)
open TerminalIndexEffective (request)
open TerminalInverseColumn (regular)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r u : PTm 1)

theorem unit_price (a : Data n) (k p x A d Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hit : Γ ⊢[PRAAx] containsUnit s τ h a k p x A d Y) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix a.F (det a k A d) a.degree) a.degree ⋏
      paid s τ h a k p x A d := by
  have hd := (ready a.modulus a.degree A k d hm).andE₂.andE₂
  have t := rank_of_unit p a.F (det a k A d) Y a.degree (request s one τ h p x)
    hp hm (sequence_length _ _ _) (shaped _ _) hd hit
  exact .andI t (price_of_unit s τ h a k p x A d Y hp hm t hit)

def units (a : Data n) (p x L R A d B e U W : PTm n) :=
  let k := scalarAt r x
  TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
    k a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree ⋏
  identity a k L R A d B e ⋏
  containsUnit s τ h a k p x A d U ⋏ containsUnit s τ h a k p x B e W

theorem tests_of_units (G V : PTm 2) (a : Data n) (p x L R A d B e U W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (src : Γ ⊢[PRAAx] units s τ h r a p x L R A d B e U W) :
    let i := ZT.ofNat (request s P τ h p x)
    let k := scalarAt r x
    Γ ⊢[PRAAx] tests s P τ h r u (ZB.ofNat G) (ZB.ofNat V)
      a p x L R (solve a k A d) (solve a k B e) i i := by
  intro i k
  dsimp only [units] at src
  ipra_rcases src as ⟨cols,f,l,b⟩
  have t := unit_price s τ h a k p x A d U hp hm l
  have v := unit_price s τ h a k p x B e W hp hm b
  have hd := (ready a.modulus a.degree A k d hm).andE₂.andE₂
  have he := (ready a.modulus a.degree B k e hm).andE₂.andE₂
  unfold identity Data.H TerminalCorrectedElement.element at f
  have eqs := reverse_pair a.F (det a k A d) (det a k B e) _ a.Z (changed a L R).D a.degree
    hm (sequence_length _ _ _) (shaped _ _) hd he t.andE₁ v.andE₁ f
  exact matched s P τ h r u G V a p x L R (solve a k A d) (solve a k B e)
    hp hm cols t.andE₂ v.andE₂ eqs

theorem support_of_units (a : TerminalTraceGram.Data 1) (G V mask L R A d B e U W H : PTm 2) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (off : Γ ⊢[PRAAx] inst2 mask p x ≐ zero ⟶
      localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat G) (ZB.ofNat V)
        ((a.field r).A r) a.degree p x (inst2 H p x))
    (onPrime : Γ ⊢[PRAAx] neg (inst2 mask p x ≐ zero) ⟶
      units s τ h r (atInput (a.field r) x) p x (inst2 L p x) (inst2 R p x)
        (inst2 A p x) (inst2 d p x) (inst2 B p x) (inst2 e p x) (inst2 U p x) (inst2 W p x)) :
    let w := programs s P τ h r (a.field r) mask L R A d B e
    Γ ⊢[PRAAx] w.support a s P τ h r (ZB.ofNat G) (ZB.ofNat V) H p x := by
  dsimp only [programs,Tables.support]
  rw [inverse_at,inverse_at,cost_at]
  refine .andI off (.impI ?_)
  exact tests_of_units s P τ h r ((a.field r).auxiliary r) G V (atInput (a.field r) x) p x
    (inst2 L p x) (inst2 R p x) (inst2 A p x) (inst2 d p x) (inst2 B p x) (inst2 e p x)
    (inst2 U p x) (inst2 W p x) hp.wk hm.wk (onPrime.wk.impE Prf.hyp0)

#print axioms unit_price
#print axioms tests_of_units
#print axioms support_of_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
