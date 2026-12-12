import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassExchange
import IPRADerivations.Core.SpecializeTactic

/-! The original class-one gain sums its unrestricted far baseline
and the selected-place near and far correction on one common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassFold

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGainSum (classOneMask subst_classOneMask)
open TerminalGainClassBalance (subst_farValue subst_nearValue)
open TerminalGainPlaceCorrection (farValue nearValue correction near_le_far)
open TerminalGainPlaceMembership (distinct subst_distinct)
open TerminalGainSelectedCount (members)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_Lam {m : ℕ} (σ : Fin n → PTm m) (h : PTm 2) (j z : PTm n) :
    Syn.subst σ (Lam h j z) = Lam h (Syn.subst σ j) (Syn.subst σ z) := by
  simp only [Lam,subst_ap2,subst_pairT,PTm.subst_succ]

def weighted (restrict near : Bool) (s : SourceData) (h : PTm 2) (j y z : PTm n) :=
  let read (t : PTm 1) := scalarAt t y
  let factor := if restrict then classOneMask (read s.modulus) j else one
  let value := if near then nearValue (read s.twist) j (read s.near) (read s.far) (read s.base)
    else farValue (read s.twist) j (read s.near) (read s.far) (read s.base)
  factor*Lam h j z*value

private theorem subst_weighted {m : ℕ} (σ : Fin n → PTm m) (restrict near : Bool)
    (s : SourceData) (h : PTm 2) (j y z : PTm n) :
    Syn.subst σ (weighted restrict near s h j y z) =
      weighted restrict near s h (Syn.subst σ j) (Syn.subst σ y) (Syn.subst σ z) := by
  cases restrict <;> cases near <;> simp only [weighted,Bool.false_eq_true,if_false,if_true,
    PTm.subst_mul,subst_scalarAt,subst_classOneMask,subst_Lam,subst_farValue,subst_nearValue,
    one,PTm.subst_succ,PTm.subst_zero]

def body (restrict near : Bool) (s : SourceData) (h : PTm 2) : PTm 2 :=
  weighted restrict near s h (var 0) (fstT (var 1)) (sndT (var 1))

theorem body_at (restrict near : Bool) (s : SourceData) (h : PTm 2) (j y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body restrict near s h) j (pairT y z) ≐ weighted restrict near s h j y z := by
  simp only [body,inst2,subst_weighted,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weighted restrict near s h (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl j,fst_pair y z,snd_pair y z] using [subst_weighted]

def unitRows (q Q : PTm n) : Fm PTm n :=
  .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶ gcd (var 0) (Syn.shift Q) ≐ one)

theorem subst_unitRows {m : ℕ} (σ : Fin n → PTm m) (q Q : PTm n) :
    (unitRows q Q).subst σ = unitRows (Syn.subst σ q) (Syn.subst σ Q) := by
  simp only [unitRows,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,Syn.subst_shift,Syn.shift_subst,
    TerminalGainPartnerCount.subst_gcd,rem,subst_ap2,Syn.subst_var,Syn.up_zero,one,PTm.subst_succ,PTm.subst_zero]
  rfl

private theorem subst_members {m : ℕ} (σ : Fin n → PTm m) (q Q places : PTm n) :
    (members q Q places).subst σ = members (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ places) := by
  simp only [members,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,Fm.subst_and,Syn.subst_shift,Syn.shift_subst,
    TerminalGainPartnerCount.subst_gcd,rem,subst_ap2,Syn.subst_var,Syn.up_zero,one,PTm.subst_succ,
    PTm.subst_zero,PTm.subst_add,subst_entry,length,subst_fstT,subst_lt]
  rfl

private theorem row_balance (s : SourceData) (h : PTm 2) (c j y z : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) (scalarAt s.modulus y))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt s.conductor y))
    (hdiv : Γ ⊢[PRAAx] dvd (scalarAt s.modulus y) (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (divB : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (read : Γ ⊢[PRAAx] scalarAt s.conductor y ≐ c*scalarAt s.modulus y)
    (units : Γ ⊢[PRAAx] unitRows (scalarAt s.modulus y) (scalarAt s.conductor y))
    (injective : Γ ⊢[PRAAx] distinct (scalarAt s.places y))
    (selectedRows : Γ ⊢[PRAAx] members (scalarAt s.modulus y) (scalarAt s.conductor y) (scalarAt s.places y)) :
    let l := length (scalarAt s.places y)
    Γ ⊢[PRAAx] TerminalGainClassExchange.columnValue s h j y z+l*weighted true false s h j y z ≐
      c*weighted false false s h j y z+l*weighted true true s h j y z := by
  intro l
  let d := scalarAt s.twist y
  let q := scalarAt s.modulus y
  let Q := scalarAt s.conductor y
  let x := scalarAt s.near y
  let N := scalarAt s.far y
  let b := scalarAt s.base y
  let F := farValue d j x N b
  let E := nearValue d j x N b
  let C := correction d j x N b
  let u := classOneMask q j
  let L := Lam h j z
  let A := ap2 (sumF TerminalGainClassBalance.body) Q
    (TerminalGainClassBalance.data d q Q j (scalarAt s.places y) x N b)
  have fibre := TerminalGainClassCount.count q Q c (le_trans (le_succ_self two) hq) read units
  have unit : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one := by
    change Γ ⊢[PRAAx] unitRows q Q at units
    have instanceAt := units.allE j
    simpa only [unitRows,Fm.subst_imp,Fm.subst_eq,rem,subst_ap2,
      TerminalGainPartnerCount.subst_gcd,Syn.subst_inst_shift,Syn.inst_zero,
      Syn.subst_var,one,PTm.subst_succ,PTm.subst_zero] using instanceAt
  have row := TerminalGainClassBalance.balance d q Q j (scalarAt s.places y) x N b
    hq hQ hdiv hx hN hb divB unit injective selectedRows
  have atClass : Γ ⊢[PRAAx] A+C*(l*u) ≐ F*c := row.eqTrans (congrMul (.eqRefl F) fibre)
  have split : Γ ⊢[PRAAx] E+C ≐ F :=
    (eq_add_of_le (near_le_far d j Q x N b (le_trans Common.one_le_two hQ) hx hN hb divB)).eqSymm
  change Γ ⊢[PRAAx] L*A+l*(u*L*F) ≐ c*(one*L*F)+l*(u*L*E)
  refine Prf.eqTrans ?_ ((congrAdd (congrMul (.eqRefl L) atClass) (.eqRefl (l*(u*L*E)))).eqTrans ?_)
  · ipra_rw [split.eqSymm]
    ipra_ring
  · ipra_ring

/-- On the common far reciprocal scale, the native class-one gain
plus the selected far fold equals the unrestricted far baseline plus
the selected near fold. -/
theorem balance (s : SourceData) (h : PTm 2) (c y z : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) (scalarAt s.modulus y))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt s.conductor y))
    (hdiv : Γ ⊢[PRAAx] dvd (scalarAt s.modulus y) (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (divB : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (read : Γ ⊢[PRAAx] scalarAt s.conductor y ≐ c*scalarAt s.modulus y)
    (units : Γ ⊢[PRAAx] unitRows (scalarAt s.modulus y) (scalarAt s.conductor y))
    (injective : Γ ⊢[PRAAx] distinct (scalarAt s.places y))
    (selectedRows : Γ ⊢[PRAAx] members (scalarAt s.modulus y) (scalarAt s.conductor y) (scalarAt s.places y)) :
    let Q := scalarAt s.conductor y
    let N := scalarAt s.far y
    let l := length (scalarAt s.places y)
    let v := pairT y z
    Γ ⊢[PRAAx] ap2 (sumF (TerminalGainPlaceAggregate.densePlaceBody true s h)) Q v+
        l*ap2 (sumF (body true false s h)) N v ≐
      c*ap2 (sumF (body false false s h)) N v+l*ap2 (sumF (body true true s h)) N v := by
  intro Q N l v
  refine (congrAdd (TerminalGainClassExchange.exchange s h y z) (.eqRefl _)).eqTrans ?_
  ipra_sum_lin on N [_inside] with [hq,hQ,hdiv,hx,hN,hb,divB,read,units,injective,selectedRows]
    using [v,l,subst_scalarAt,length,subst_distinct,subst_members,subst_unitRows]
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  ipra_rw [TerminalGainClassExchange.body_at s h j (sh y) (sh z),
    body_at true false s h j (sh y) (sh z),body_at false false s h j (sh y) (sh z),
    body_at true true s h j (sh y) (sh z)]
  exact row_balance s h (sh c) j (sh y) (sh z) hq hQ hdiv hx hN hb divB read units injective selectedRows

#print axioms balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassFold
