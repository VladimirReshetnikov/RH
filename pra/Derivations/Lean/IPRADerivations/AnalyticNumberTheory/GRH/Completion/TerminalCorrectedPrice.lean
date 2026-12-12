import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedSupport

/-! Price a corrected table at the same mesh as the unrounded
class and unit place sums. The scale of the finite corrections
is independent of the denominator of the archimedean bound. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedPrice

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open PolynomialBisection (zle_congr)
open TerminalCorrectedGain (net aggregate)
open TerminalGainFold (weighted)
open TerminalGainPrice (charge target at_variable)
open TerminalGainTable (table)
open TerminalGainWeight (column column_reads)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPlacePrice (mesh)
open TerminalPlaceSchedule (balance)
open TerminalSourceBudget (support rounded rounding weights)
open TerminalSourceCredit (count factor lossBound)
open TerminalSourceGain (copiesAt)
open TerminalSourceMeshPrice (check value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjust (S D L : PTm n) (v δ b A E : ZT n)
    (hs : Γ ⊢[PRAAx] le one S)
    (arch : Γ ⊢[PRAAx] zle (target one L one (v+δ) b) (ZT.ofNat D*A))
    (finite : Γ ⊢[PRAAx] zle (ZT.ofNat D*E) (ZT.ofNat (S*fact L)*δ)) :
    Γ ⊢[PRAAx] zle (target S L one v b) (ZT.ofNat D*(ZT.ofNat S*A-E)) := by
  unfold target at arch ⊢
  ipra_zle 𝔞 S*zsl arch + zsl finite + 𝔞 (two*fact L)*sl hs

variable {Δ : List (Fm PTm 1)}

def cost (E : ZB) (N S D M L : PTm 1) (δ : ZT 1) :=
  zle (ZT.ofNat D*(weighted E (column M L)).sum N (var 0)) (ZT.ofNat (S*fact L)*δ)

theorem paid (a E : ZB) (N C S m D M L : PTm 1) (v δ b : ZT 1)
    (hs : Δ ⊢[PRAAx] le one S) (hm : Δ ⊢[PRAAx] le one m) (hD : Δ ⊢[PRAAx] le one D)
    (h : Δ ⊢[PRAAx] le N C) (hM : Δ ⊢[PRAAx] le one M) (hL : Δ ⊢[PRAAx] le (M*N) L)
    (funded : Δ ⊢[PRAAx] le (charge (net a E S) N (var 0) D) M)
    (arch : Δ ⊢[PRAAx] zle (target one L one (v+δ) b)
      (ZT.ofNat D*(weighted a (column M L)).sum N (var 0)))
    (finite : Δ ⊢[PRAAx] cost E N S D M L δ) :
    let T := table (net a E S) N C (var 0)
    let R := mesh T C m D
    Δ ⊢[PRAAx] balance T C S D R (R*C) v b := by
  intro T R
  have logs := column_reads (Γ := Δ) M L N (var 0)
  simp only [at_variable] at logs
  have eq := aggregate (Γ := Δ) a E S (column M L) N (var 0)
  rw [at_variable] at eq
  refine TerminalGainPrice.price (net a E S) (column M L) N C (var 0) D S m M L one v b hD hm h hM hL
    (le_congr (.eqRefl _) (one_mul M).eqSymm funded) logs ?_
  exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq eq])
    (adjust S D L v δ b _ _ hs arch finite)

def corrected (s : SourceData) (E : ZB) (r S : PTm 1) :=
  net (copiesAt s r) E S

def demandAt (s : SourceData) (E : ZB) (r S D N : PTm 1) :=
  charge (corrected s E r S) N (var 0) D

def capsAt (s : SourceData) (E : ZB) (r S N C : PTm 1) :=
  table (corrected s E r S) N C (var 0)

def demand (s : SourceData) (E : ZB) (r S D : PTm 1) :=
  demandAt s E r S D (count s)

def caps (s : SourceData) (E : ZB) (r S C : PTm 1) :=
  capsAt s E r S (count s) C

theorem at_extended (s : SourceData) (E : ZB) (r N C S m D J M L : PTm 1) (v δ b g : ZT 1)
    (hs : Δ ⊢[PRAAx] le one S) (hm : Δ ⊢[PRAAx] le one m) (hD : Δ ⊢[PRAAx] le one D)
    (long : Δ ⊢[PRAAx] le (count s) N) (h : Δ ⊢[PRAAx] le N C)
    (hM : Δ ⊢[PRAAx] le one M) (hL : Δ ⊢[PRAAx] le (M*N) L)
    (funded : Δ ⊢[PRAAx] le (demandAt s E r S D N) M)
    (hF : Δ ⊢[PRAAx] le one s.baseLogDen) (hQ : Δ ⊢[PRAAx] le one s.conductor)
    (hx : Δ ⊢[PRAAx] le one s.near) (hN : Δ ⊢[PRAAx] le s.near s.far)
    (hb : Δ ⊢[PRAAx] le one s.base) (div : Δ ⊢[PRAAx] dvd (s.conductor*s.far) s.base)
    (hp : Δ ⊢[PRAAx] le s.far s.exceptionPrime) (hJ : Δ ⊢[PRAAx] le one J)
    (loss : Δ ⊢[PRAAx] le (factor s*ap2 (sumF (s.lossCost M (fact L))) (count s) (var 0))
      (lossBound s (fact L)))
    (gain : Δ ⊢[PRAAx] zle g (ZT.ofNat J*ZT.ofNat (value s M L)))
    (pay : Δ ⊢[PRAAx] check s r D one J M L (v+δ) b g)
    (finite : Δ ⊢[PRAAx] cost E N S D M L δ) :
    let T := capsAt s E r S N C
    let R := mesh T C m D
    Δ ⊢[PRAAx] balance T C S D R (R*C) v b := by
  intro T R
  have cmp := TerminalSourceMeshPrice.at_gain s r D one J M L (v+δ) b g
    hQ hx hN hb div hp hJ gain pay
  refine paid (copiesAt s r) E N C S m D M L v δ b hs hm hD h hM hL funded ?_ finite
  have eq := TerminalCorrectedSupport.unchanged (Γ := Δ) s r (column M L) N (var 0)
  simp only [at_variable] at eq
  have same := eq hQ hx hN hb div hp long
  have short := TerminalSourceGain.copied s (weights s M L) r (count s) M L D _ (rounding s M L) _
    hF (support s M L hQ hx hN hb div) (le_refl _) (rounded s M L hp)
    (TerminalSourceCredit.cleared s (weights s M L) r D (fact L) _ (rounding s M L) _ hF loss cmp)
  exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq same,count]) short

theorem at_gain (s : SourceData) (E : ZB) (r C S m D J M L : PTm 1) (v δ b g : ZT 1)
    (hs : Δ ⊢[PRAAx] le one S) (hm : Δ ⊢[PRAAx] le one m) (hD : Δ ⊢[PRAAx] le one D)
    (h : Δ ⊢[PRAAx] le (count s) C)
    (hM : Δ ⊢[PRAAx] le one M) (hL : Δ ⊢[PRAAx] le (M*count s) L)
    (funded : Δ ⊢[PRAAx] le (demand s E r S D) M)
    (hF : Δ ⊢[PRAAx] le one s.baseLogDen) (hQ : Δ ⊢[PRAAx] le one s.conductor)
    (hx : Δ ⊢[PRAAx] le one s.near) (hN : Δ ⊢[PRAAx] le s.near s.far)
    (hb : Δ ⊢[PRAAx] le one s.base) (div : Δ ⊢[PRAAx] dvd (s.conductor*s.far) s.base)
    (hp : Δ ⊢[PRAAx] le s.far s.exceptionPrime) (hJ : Δ ⊢[PRAAx] le one J)
    (loss : Δ ⊢[PRAAx] le (factor s*ap2 (sumF (s.lossCost M (fact L))) (count s) (var 0))
      (lossBound s (fact L)))
    (gain : Δ ⊢[PRAAx] zle g (ZT.ofNat J*ZT.ofNat (value s M L)))
    (pay : Δ ⊢[PRAAx] check s r D one J M L (v+δ) b g)
    (finite : Δ ⊢[PRAAx] cost E (count s) S D M L δ) :
    let T := caps s E r S C
    let R := mesh T C m D
    Δ ⊢[PRAAx] balance T C S D R (R*C) v b := by
  exact at_extended s E r (count s) C S m D J M L v δ b g hs hm hD (le_refl _) h hM hL
    funded hF hQ hx hN hb div hp hJ loss gain pay finite

#print axioms adjust
#print axioms at_extended
#print axioms at_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedPrice
