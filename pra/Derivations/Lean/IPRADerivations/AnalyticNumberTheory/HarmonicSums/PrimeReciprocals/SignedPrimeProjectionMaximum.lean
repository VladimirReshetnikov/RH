import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerMaximum
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionEntries

/-! # The least common finite bound on the projected rows

For a fixed lift, the projection may vary with both the pair and
the prime. Take a maximum over pairs separately at each prime and
multiply these prime powers. Local Smith operators realize this
price on the very same columns as the two test pairings. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Primes (prime)
open RationalLocalClearing (projectedTarget rowClearMat optimal_target subst_restrictionCost)
open RationalMatrixTraceAndProjectors (subst_metricProjector)
open Valuation (val)
open ValuationAdd (le_val_of_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p i m N D x : PTm n} (A : Projection 2)

def exponent := A.cost (fstT (var 1))

def minimum (m N x : PTm n) := PrimePowerMaximum.product A.exponent m N x

ipra_subst minimum [PrimePowerMaximum.subst_product]

theorem minimum_pos (m N x : PTm n) : Γ ⊢[PRAAx] le one (A.minimum m N x) :=
  PrimePowerMaximum.positive _ _ _ _

theorem exponent_at (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.exponent i (pairT p x) ≐ (A.atEntry i (pairT p x)).cost p := by
  simp only [exponent,cost,atEntry,inst2,subst_restrictionCost,subst_metricProjector,subst_fstT,
    Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair p x] using [subst_restrictionCost,subst_metricProjector]

theorem minimum_covers (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le ((A.atEntry i (pairT p x)).cost p) (val p (A.minimum m N x)) :=
  le_congr (A.exponent_at i p x) (.eqRefl _) (PrimePowerMaximum.covers A.exponent x hp hn hi)

variable {Δ : List (Fm PTm 1)} {s : Scale} {u f : PTm 2} {m N D d g S : PTm 1}

theorem minimum_dvd (hd : Δ ⊢[PRAAx] le one D) (h : Δ ⊢[PRAAx] A.tests m N D) :
    Δ ⊢[PRAAx] dvd (A.minimum m N (var 0)) D := by
  refine PrimePowerMaximum.minimal hd ?_
  unfold PrimePowerMaximum.bounds
  ipra_enter [hi] with [hd]
  have test := h.allOpen.wk.impE hi
  refine .allI (.impI (.impI ?_))
  have ch := (test.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  have den : scalarAt D (var 2 : PTm 3) = Syn.shift (Syn.shift D) := by
    have eq := congrArg Syn.shift (congrArg Syn.shift (GRH.TerminalGainPrice.at_variable D))
    simp only [Syn.shift,subst_scalarAt,Syn.subst_var] at eq
    exact eq
  rw [den] at ch
  have pos := hd.shift
  simp only [Fm.shift,subst_le,PTm.subst_succ,PTm.subst_zero] at pos
  have price := le_val_of_dvd (Prf.hyp0 (φ := prime (var 0))).andE₁ (Common.pos_of_one_le pos.wk.wk) ch.andE₂
  exact le_congr (A.exponent_at _ _ _).eqSymm (.eqRefl _) price

def sources (N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    (A.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))).setup (var 0))

def smith :=
  let P := A.atEntry (fstT (var 1 : PTm 2)) (pairT (var 0) (sndT (var 1)))
  rowClearMat (var 0) (projectedTarget (var 0) P.H P.V P.F P.b P.k P.d) P.k P.d

theorem smith_operators
    (src : indexed Δ m ⊢[PRAAx] A.sources (atIndex N)) :
    indexed Δ m ⊢[PRAAx] A.operators (atIndex N) (atIndex (A.minimum m N (var 0))) A.smith zero := by
  have ix := index_lt (Γ := Δ) m
  unfold operators
  ipra_enter [hn,hp] with [ix] using [subst_minimum,atIndex,scalarAt,subst_fstT,subst_sndT]
  have a := (src.allOpen.wk.wk.impE hn).impE hp
  refine .andI a ?_
  let P := A.atEntry (fstT (var 1 : PTm 2)) (pairT (var 0) (sndT (var 1)))
  have opt := optimal_target hp a.andE₁ P.F P.d
  have price := A.minimum_covers (sndT (var 1)) hp hn ix
  refine .andI opt.andE₂.andE₁ (.andI opt.andE₂.andE₂.andE₁ (.andI ?_ (.orI₁ opt.andE₁)))
  apply PolynomialBisection.zle_congr (ZT.toZ_eq opt.andE₂.andE₂.andE₂).symm rfl
  exact le_congr (add_zero _).eqSymm (add_zero _).eqSymm price

theorem tests_of_sources
    (src : indexed Δ m ⊢[PRAAx] A.sources s.index.N)
    (pair : indexed Δ m ⊢[PRAAx] pairedTests s.index A u f d g S) :
    Δ ⊢[PRAAx] A.tests m s.N (A.minimum m s.N (var 0)) :=
  tests_of_operators (A.smith_operators src) pair

#print axioms minimum_covers
#print axioms minimum_dvd
#print axioms smith_operators
#print axioms tests_of_sources

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
