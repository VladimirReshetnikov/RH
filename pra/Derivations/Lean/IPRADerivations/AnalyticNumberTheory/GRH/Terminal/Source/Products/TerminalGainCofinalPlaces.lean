import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassFold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainConductorUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces

/-! Class-gain place and conductor premises for the actual cofinal
source, using its original computed list of selected places. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalPlaces

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod placePeriodExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces field_fit fixedPlaces radix_room totalPlaceCount width)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainPlaceMembership (distinct)
open TerminalGainSelectedCount (members)
open TerminalGainClassFold (unitRows)
open BehrendSelectedOriginalPlaces (selectedPlaces selected_place_member selected_places_distinct)
open BehrendOriginalPlaces (q1 placeList placeGenerator coefficient radix l0)
open BehrendShellScale (side)
open BehrendShellPlaces (places)
open BehrendShellExponents (exponents indices)
open BehrendDigitShell (shellCount shellRadius)
open FiniteLargestFiber (classList selectedClass)
open private leastExponent from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks
open private firstOutside parameters from
  IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendShellScale

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_conductor {m : ℕ} (σ : Fin n → PTm m) (q x : PTm n) :
    Syn.subst σ (conductor q x) = conductor (Syn.subst σ q) (Syn.subst σ x) := by
  simp only [conductor,fieldExponent,placePeriod,placePeriodExponent,leastExponent,Search.mu,
    subst_ap2,subst_pairT,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,num,two,one]

private theorem subst_selectedPlaces {m : ℕ} (σ : Fin n → PTm m) (N W q s : PTm n) :
    Syn.subst σ (selectedPlaces N W q s) =
      selectedPlaces (Syn.subst σ N) (Syn.subst σ W) (Syn.subst σ q) (Syn.subst σ s) := by
  simp only [selectedPlaces,placeList,places,exponents,indices,radix,placeGenerator,coefficient,l0,q1,
    shellCount,shellRadius,classList,selectedClass,Foundations.FilteredEnumerationCode.list,
    Foundations.FilteredEnumerationCode.data,Foundations.FilteredEnumerationCode.subst_count,FiniteLargestFiber.subst_count,subst_sequence,
    side,firstOutside,parameters,placePeriodExponent,leastExponent,Search.mu,PTm.subst_pred,pw,
    subst_ap2,subst_pairT,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,PTm.subst_add,num,two,one]

private theorem subst_q1 {m : ℕ} (σ : Fin n → PTm m) (q s : PTm n) :
    Syn.subst σ (q1 q (placePeriodExponent s) s) =
      q1 (Syn.subst σ q) (placePeriodExponent (Syn.subst σ s)) (Syn.subst σ s) := by
  simp only [q1,coefficient,l0,placePeriodExponent,leastExponent,Search.mu,
    subst_ap2,subst_pairT,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,num,two,one]

private theorem source_members (N W q s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h4 : Γ ⊢[PRAAx] dvd (two*two) q) :
    Γ ⊢[PRAAx] members q (q1 q (placePeriodExponent s) s) (selectedPlaces N W q s) := by
  unfold members
  ipra_enter [live] with [hq,h4] using [subst_selectedPlaces,subst_q1,subst_entry,length,
    TerminalGainPartnerCount.subst_gcd,rem,subst_ap2]
  let sh (t : PTm n) := Syn.shift t
  exact selected_place_member (sh N) (sh W) (sh q) (sh s) (var 0) hq h4 live

private theorem subst_period {m : ℕ} (σ : Fin n → PTm m) (s : PTm n) :
    Syn.subst σ (placePeriod s) = placePeriod (Syn.subst σ s) := by
  simp only [placePeriod,placePeriodExponent,leastExponent,Search.mu,subst_ap2,subst_pairT,
    PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,num]

private theorem source_distinct (N W q s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W N))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) N) W)
    (hq : Γ ⊢[PRAAx] le one q) (h4 : Γ ⊢[PRAAx] dvd (two*two) q) :
    Γ ⊢[PRAAx] distinct (selectedPlaces N W q s) := by
  unfold distinct
  ipra_enter [hiLive,hjLive,same] with [hN,hW,lo,hi,room,hq,h4]
    using [subst_selectedPlaces,subst_period,subst_entry,length,subst_ap2]
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  refine .orE (lt_or_le i j) ?_ ?_
  · ipra_branch order with [hN,hW,lo,hi,room,hq,h4,hjLive,same]
    exact .botE _ ((selected_places_distinct (sh N) (sh W) (sh q) (sh s) i j hN hW lo hi room hq h4 order hjLive).impE same)
  · ipra_branch ji with [hN,hW,lo,hi,room,hq,h4,hiLive,same]
    refine .orE (lt_or_le j i) ?_ ?_
    · ipra_branch order with [hN,hW,lo,hi,room,hq,h4,hiLive,same]
      exact .botE _ ((selected_places_distinct (sh N) (sh W) (sh q) (sh s) j i hN hW lo hi room hq h4 order hiLive).impE same.eqSymm)
    · ipra_branch ij with [ji]
      exact le_antisymm ij ji

theorem lifted_units (q x : PTm n) (hq : Γ ⊢[PRAAx] le two q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    Γ ⊢[PRAAx] unitRows q (conductor q x) := by
  unfold unitRows
  ipra_enter [] with [hq,six]
  simpa only [Syn.shift,subst_conductor] using
    (TerminalGainConductorUnits.lift_unit (Syn.shift q) (Syn.shift x) (var 0) hq six)

theorem place_guards {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (h4 : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus) :
    Γ ⊢[PRAAx] distinct (fixedPlaces s x t) ⋏
      members s.leftModulus (conductor s.leftModulus x) (fixedPlaces s x t) := by
  let W := (atNear s x t).geometry.scale
  let R := fieldExponent x
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have fit := field_fit s x t baseLarge
  have room := radix_room s x t large
  exact .andI (source_distinct (width t) W s.leftModulus R fit.andE₂.andE₁ fit.andE₁
    fit.andE₂.andE₂.andE₁ fit.andE₂.andE₂.andE₂ room hq h4) (source_members (width t) W s.leftModulus R hq h4)

theorem fibre_read {Γ : List (Fm PTm 1)} (q x : PTm 1) :
    Γ ⊢[PRAAx] conductor q x ≐ totalPlaceCount x*q :=
  mul_comm _ _

#print axioms place_guards
#print axioms lifted_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalPlaces
