import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeClearedFamily
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUnitCost

/-! # A rational multiplier and a natural prime correction

The sole mesh cost is paid on the multiplier. There is no mass
assumption on the local values being tested or on the correction. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainCopies (copies constant_at)
open GRH.TerminalGainPrice (at_shift)
open GRH.TerminalGainWeight (column size)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalLogarithmRate (under)
open RationalPrimeValuation (value subst_value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Δ : List (Fm PTm n)}

def multiplierRow (q : PTm 1) : ZB :=
  let y := value (var 0) (scalarAt q (var 1))
  ⟨y.pos,y.neg⟩

theorem multiplier_at (q c : PTm 1) (p x : PTm n) :
    ZT.toZ Δ ((copies (multiplierRow q) c).val p x) =
      ZT.toZ Δ (ZT.ofNat (scalarAt c x)*value p (scalarAt q x)) := by
  have h : (multiplierRow q).val p x = value p (scalarAt q x) := by
    change (value (var 0) (scalarAt q (var 1))).subst ![p,x] = _
    simp only [subst_value,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [copies,weighted_value,constant_at,h]

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L q X m S E T : PTm 1} {ζ : ZT 1}

def multiplierPrice (s : Scale) (q M X : PTm 1) (ζ : ZT 1) :=
  under (zabs (numeratorOf q)) (denominatorOf q) (s.U*s.F) ζ ⋏
  lt (denominatorOf q) s.N ⋏
  le (size (copies (multiplierRow q) s.c) s.N (var 0)) (s.c*M) ⋏
  zle (ζ+ZT.ofNat (s.U*s.F)) (ZT.ofNat X)

theorem multiplier_price (hw : s.w = column M L) (hf : s.F = fact L)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (h : Γ ⊢[PRAAx] multiplierPrice s q M X ζ) :
    Γ ⊢[PRAAx] bound s (ZT.ofNat zero) (copies (multiplierRow q) s.c) (ZT.ofNat X) := by
  unfold multiplierPrice at h
  ipra_rcases h as ⟨arch,cover,mesh,pay⟩
  refine integral_transfer hw hf ht hm hl arch cover ?_ mesh ?_
  · unfold clears
    ipra_enter [_hi,_hp]
    refine zle_congr ?_ rfl (zle_refl _)
    rw [multiplier_at,at_shift,at_shift]
    rfl
  ipra_zle 𝔞 (s.K*s.U*s.F)*zsl pay

def multiplied (s : Scale) (t f : PTm 2) (q S : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
    let y := inst2 t (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
    zle (ZT.ofNat (Syn.shift S)*(-value (var 0) y -
      ZT.ofNat (Syn.shift s.c)*value (var 0) (Syn.shift q)))
      (ZT.ofNat (Syn.shift s.c*inst2 f (var 0) (var 1))))

theorem multiplied_excess {t f : PTm 2} (h : Γ ⊢[PRAAx] multiplied s t f q S) :
    Γ ⊢[PRAAx] excess s (row (finiteValues t).finite (finiteValues t).weight)
      (copies (multiplierRow q) s.c) f S := by
  unfold excess
  ipra_enter [hi,hp]
  have localFee := (h.allOpen.wk.wk.impE hi).impE hp
  refine zle_congr ?_ rfl localFee
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_sub,row_at,
    ZT.toZ_eq (finiteValues_at _ _ _ _),multiplier_at,at_shift,at_shift]
  rfl

theorem priced_family {t f : PTm 2} {B : ZB} (hw : s.w = column M L)
    (hu : s.U = S*E)
    (units : Γ ⊢[PRAAx] ap2 (sumF (f*s.w)) s.N (var 0) ≐ T)
    (price : indexed Γ m ⊢[PRAAx] bound s.index (ZT.ofNat zero) B (ZT.ofNat (atIndex X)))
    (cmp : indexed Γ m ⊢[PRAAx] excess s.index
      (row (finiteValues t).finite (finiteValues t).weight) B (sndB f) (atIndex S)) :
    Γ ⊢[PRAAx] (finiteValues t).each s m (ZT.ofNat (X+E*T)) := by
  apply factors_of_indexed
  have zero_at : realAt (finiteValues t).arch = ZT.ofNat zero := by
    change (⟨inst2 zero _ _,inst2 zero _ _⟩ : ZT 1) = _
    simp [inst2,ZT.ofNat]
  rw [zero_at]
  have col : s.index.w = column (atIndex M) (atIndex L) := by
    change sndB s.w = _
    rw [hw,index_column]
  have ui : s.index.U = atIndex S*atIndex E := by
    change atIndex s.U = _
    rw [hu]
    exact PTm.subst_mul _ _ _
  have pay := with_excess col ui price (index_units m units) cmp
  refine mono pay (zle_refl _) (zle_refl _) ?_
  simp only [atIndexZ,atIndex,scalarAt,ZT.subst_ofNat,PTm.subst_add,PTm.subst_mul]
  ipra_zle 0

theorem multiplied_family {t f : PTm 2} (hw : s.w = column M L) (hf : s.F = fact L)
    (hu : s.U = S*E)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (units : Γ ⊢[PRAAx] ap2 (sumF (f*s.w)) s.N (var 0) ≐ T)
    (price : indexed Γ m ⊢[PRAAx] multiplierPrice s.index q (atIndex M) (atIndex X) ζ)
    (cmp : indexed Γ m ⊢[PRAAx] multiplied s.index t (sndB f) q (atIndex S)) :
    Γ ⊢[PRAAx] (finiteValues t).each s m (ZT.ofNat (X+E*T)) := by
  have col : s.index.w = column (atIndex M) (atIndex L) := by
    change sndB s.w = _
    rw [hw,index_column]
  have idx : s.index.F = fact (atIndex L) := by
    change atIndex s.F = _
    rw [hf]
    simp only [atIndex,scalarAt,fact,subst_ap2,PTm.subst_zero]
  have hi : indexed Γ m ⊢[PRAAx] le one (s.index.U*s.index.F) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index m ht
  have mi : indexed Γ m ⊢[PRAAx] le one (atIndex M) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index m hm
  have li : indexed Γ m ⊢[PRAAx] le (atIndex M*s.index.N) (atIndex L) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul] using at_index m hl
  exact priced_family hw hu units (multiplier_price col idx hi mi li price) (multiplied_excess cmp)

#print axioms multiplier_price
#print axioms multiplied_excess
#print axioms priced_family
#print axioms multiplied_family

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
