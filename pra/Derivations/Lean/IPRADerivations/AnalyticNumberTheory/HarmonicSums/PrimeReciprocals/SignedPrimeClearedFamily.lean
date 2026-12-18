import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjection

/-! # A separate clearing scalar for each member of a finite family

The tested rational code can vary with the prime. The clearing scalar
must be the same at every prime of one member, and is evaluated at the
paired index. Its logarithm is priced directly at the output scale. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column size)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonnegativeTail nonzero value value_power value_multiply subst_nonzero)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open private component from IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

variable {n : ℕ} {Δ : List (Fm PTm n)}

theorem row_at (R : ZB) (u : PTm 2) (p y : PTm n) :
    (row R u).val p y = (weighted R u).val (fstT y) (pairT p (sndT y)) :=
  congrArg₂ ZT.mk (component (R.pos*u) p y) (component (R.neg*u) p y)

theorem value_after_clearing {p q y c : PTm n} (hp : Δ ⊢[PRAAx] prime p)
    (hq : Δ ⊢[PRAAx] nonzero q) (hy : Δ ⊢[PRAAx] nonzero y)
    (h : Δ ⊢[PRAAx] integral p (multiply (power q c) y)) :
    Δ ⊢[PRAAx] zle (-(value p y)) (ZT.ofNat c*value p q) := by
  have eq := value_power p q c hp hq
  have prod := (value_multiply _ _ _ hp eq.andE₁ hy).andE₂
  have d := denominator_valuation_zero p _ hp h
  have lo : Δ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply (power q c) y)) :=
    le_congr ((zero_add _).eqTrans d).eqSymm (.eqRefl _) (zero_le _)
  ipra_zle zsl lo with -ZT.toZ_eq prod - ZT.toZ_eq eq.andE₂

variable {Γ : List (Fm PTm 1)} {s : Scale} {q M L m : PTm 1} {t : PTm 2} {ζ H : ZT 1}

def clearedValues (s : Scale) (t : PTm 2) (q : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
    let y := inst2 t (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
    nonzero y ⋏ integral (var 0) (multiply (power (Syn.shift q) (Syn.shift s.c)) y))

theorem clears_values (hq : Γ ⊢[PRAAx] nonzero q)
    (tests : Γ ⊢[PRAAx] clearedValues s t q) :
    Γ ⊢[PRAAx] clears s (row (finiteValues t).finite (finiteValues t).weight) q := by
  unfold clears
  ipra_enter [hi,hp] with [hq] using [subst_nonzero]
  have h := (tests.allOpen.wk.wk.impE hi).impE hp
  rw [row_at]
  exact zle_congr (ZT.toZ_eq (finiteValues_at t (fstT (var 1)) (var 0) (sndT (var 1)))).symm
    rfl (value_after_clearing hp hq h.andE₁ h.andE₂)

def mass (s : Scale) (t : PTm 2) :=
  size (row (finiteValues t).finite (finiteValues t).weight) s.N (var 0 : PTm 1)

/-- The mesh may charge either the prime-dependent row or the single
rational clearing scalar. These options can vary with the index. -/
def clearingMesh (s : Scale) (t : PTm 2) (q M : PTm 1) :=
  le (mass s t) (s.c*M) ⋎ le (zabs (numeratorOf q)*denominatorOf q) (pw two M)

theorem cleared_family (hw : s.w = column M L) (hf : s.F = fact L)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : indexed Γ m ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q)
      (s.index.U*s.index.F) ζ)
    (cover : indexed Γ m ⊢[PRAAx] nonnegativeTail q s.index.N)
    (tests : indexed Γ m ⊢[PRAAx] clearedValues s.index t q)
    (mesh : indexed Γ m ⊢[PRAAx] clearingMesh s.index t q (atIndex M))
    (pay : indexed Γ m ⊢[PRAAx] zle (ζ+ZT.ofNat (s.index.U*s.index.F)) (atIndexZ H)) :
    Γ ⊢[PRAAx] (finiteValues t).each s m H := by
  apply factors_of_indexed
  have zero_at : realAt (finiteValues t).arch = ZT.ofNat zero := by
    change (⟨inst2 zero _ _,inst2 zero _ _⟩ : ZT 1) = _
    simp [inst2,ZT.ofNat]
  rw [zero_at]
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
  have localCap := clears_values arch.andE₁.andE₁ tests
  have fee : indexed Γ m ⊢[PRAAx] zle
      (ZT.ofNat (s.index.U*s.index.F)*(ZT.ofNat (s.index.U*s.index.F)*ZT.ofNat zero+
        ZT.ofNat s.index.K*ζ)+ZT.ofNat (s.index.K*(s.index.U*s.index.F)*s.index.U*s.index.F))
      (ZT.ofNat (s.index.K*(s.index.U*s.index.F))*atIndexZ H) := by
    ipra_zle 𝔞 (s.index.K*s.index.U*s.index.F)*zsl pay
  refine .orE mesh ?_ ?_
  · exact integral_transfer_tail col idx hi.wk mi.wk li.wk arch.wk cover.wk localCap.wk .hyp0 fee.wk
  refine of_primes col ?_ (zle_refl _) (clears_le localCap.wk) (zle_refl _)
  exact integral_transfer_tail col idx hi.wk mi.wk li.wk arch.wk cover.wk
    (multiplier_clears _ _) (multiplier_mesh _ _ arch.andE₁.andE₁.wk .hyp0) fee.wk

#print axioms value_after_clearing
#print axioms clears_values
#print axioms cleared_family

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
