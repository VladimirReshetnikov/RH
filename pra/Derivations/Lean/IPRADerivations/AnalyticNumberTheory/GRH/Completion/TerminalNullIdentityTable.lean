import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIdentityRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlocks

/-! In each block of h+1 tests, take the pairing column from Y and
the remaining h columns from the packet identity. The slot order
matches the flattened price lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthPackedMinor (width)
open TerminalJetResidueProducts (zeroCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def slotValue (Y I i u a : PTm n) :=
  sel (eqb a zero) (cell Y i u) (cell I i (pred a))
ipra_subst slotValue [sel]

private def formBody : PTm 3 :=
  let d := fstT (var 2)
  let Y := fstT (sndT (var 2))
  let I := sndT (sndT (var 2))
  slotValue Y I (var 0) (quo (var 1) d) (rem (var 1) d)

def formTable (P Y h N : PTm n) :=
  table formBody h (succ h * N) (pairT (succ h) (pairT Y (residueIdentity P h)))

ipra_subst formTable

private theorem read_form (P Y h N i u a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N)
    (ha : Γ ⊢[PRAAx] lt a (succ h)) :
    Γ ⊢[PRAAx] cell (formTable P Y h N) i (slot h u a) ≐
      slotValue Y (residueIdentity P h) i u a := by
  let j := slot h u a
  let I := residueIdentity P h
  let x := pairT (succ h) (pairT Y I)
  have raw : Γ ⊢[PRAAx] Syn.subst ![i,j,x] formBody ≐
      slotValue Y I i (quo j (succ h)) (rem j (succ h)) := by
    ipra_eval [formBody,x]
  refine (table_lookup formBody h (succ h * N) x i j hi (slot_lt h N u a hu ha)).eqTrans
    (raw.eqTrans ?_)
  have e := Division.div_mod_add_mul (x := a) (k := u) (Γ := Γ) (.eqRefl (succ h))
  have d := Division.div_mod_of_lt (.eqRefl _) ha
  have js : Γ ⊢[PRAAx] j ≐ a + succ h * u := add_comm _ _
  have uq := (congrAp2 quoF js (.eqRefl (succ h))).eqTrans
    (e.andE₁.eqTrans ((congrAdd d.andE₁ (.eqRefl _)).eqTrans (zero_add u)))
  have ar := (congrAp2 remF js (.eqRefl (succ h))).eqTrans (e.andE₂.eqTrans d.andE₂)
  ipra_rw [uq,ar]

theorem pairing_cell (P Y h N i u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] cell (formTable P Y h N) i (slot h u zero) ≐ cell Y i u :=
  (read_form P Y h N i u zero hi hu (Common.one_le_succ h)).eqTrans
    (sel_one (eqb_of_eq (.eqRefl zero)))

theorem coordinate_cell (P Y h N i u t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] cell (formTable P Y h N) i (slot h u (succ t)) ≐ cell (residueIdentity P h) i t := by
  refine (read_form P Y h N i u (succ t) hi hu (Order.succ_le_succ ht)).eqTrans ?_
  unfold slotValue
  ipra_rw [sel_zero (eqb_zero_of_gt (Common.one_le_succ t)),pred_succ]

theorem coordinate_column (P Y h N u t : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] identityColumn P (formTable P Y h N) h (slot h u (succ t)) t := by
  unfold identityColumn
  ipra_enter [hi] with [hu,ht]
  exact coordinate_cell _ _ _ _ _ _ _ hi hu ht

/-- A cheap row has a zero coordinate at every successor slot whose
individual block price exceeds that row's cost. -/
theorem cheap_coordinate (p D S Y h N B i u t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let A := formTable P Y h N
    let m := succ h * N
    let W := flatten h N B
    let g := basis p D S A h m W
    let X := costs p D S A h m W
    (Γ ⊢[PRAAx] lt (entry X i) (entry (entry B u) (succ t))) →
    (Γ ⊢[PRAAx] zeroCoordinates (cell g i t) (width P)) := by
  intro P A m W g X low
  have ts := Order.succ_le_succ ht
  exact basis_zero_of_identity p D S A h m W i (slot h u (succ t)) t hp hD hi
    (slot_lt h N u _ hu ts) ht (coordinate_column P Y h N u t hu ht)
    (lt_congr (.eqRefl _) (flatten_at h N B u _ hu ts).eqSymm low)

#print axioms pairing_cell
#print axioms coordinate_cell
#print axioms coordinate_column
#print axioms cheap_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
