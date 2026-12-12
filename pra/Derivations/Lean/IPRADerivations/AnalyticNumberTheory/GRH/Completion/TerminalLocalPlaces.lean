import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitCeiling

/-! The local matrix test is needed only at primes dividing the
denominator of the norm or having strictly negative signed cap.
This applies to the original determinant, before powering. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPlaces

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr zle_scale zle_add zle_refl)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalPrimeProductHeight (signedBounds signedCap)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def active (p x : PTm n) (e : ZT n) :=
  dvd p (denominatorOf x) ⋎ lt e.pos e.neg

theorem of_integral (p x S m : PTm n) (e : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] integral p x) (he : Γ ⊢[PRAAx] le e.neg e.pos) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p x)) (ZT.ofNat m*e) := by
  have hz := denominator_valuation_zero p x hp hi
  have hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p x) := by
    change Γ ⊢[PRAAx] le (zero+(value p x).neg) ((value p x).pos+zero)
    exact le_congr ((zero_add _).eqTrans hz).eqSymm (.eqRefl _) (zero_le _)
  have hw : Γ ⊢[PRAAx] zle (ZT.ofNat zero) e :=
    le_congr (zero_add _).eqSymm (add_zero _).eqSymm he
  have both := zle_add (zle_scale S hv) (zle_scale m hw)
  refine zle_congr ?_ ?_ (zle_add both (zle_refl (-(ZT.ofNat S*value p x))))
  all_goals
    simp only [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring

theorem of_active (p x S m : PTm n) (e : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] active p x e ⟶ zle (-(ZT.ofNat S*value p x)) (ZT.ofNat m*e)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p x)) (ZT.ofNat m*e) := by
  ipra_cases (lt_or_le e.pos e.neg) as [hneg,he] with [hp,h]
  · exact h.impE (.orI₂ hneg)
  · ipra_by_cases hd : dvd p (denominatorOf x) with *
    · exact h.impE (.orI₁ hd)
    · exact of_integral p x S m e hp hd he

def row (A m T S p : PTm n) :=
  let e := signedCap T p
  active p (determinant A m) e ⟶ TerminalLocalPower.test A m p e.pos e.neg S

def sparse (A m T C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    row (Syn.shift A) (Syn.shift m) (Syn.shift T) (Syn.shift S) (var 0))

theorem bound (A m T S p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (h : Γ ⊢[PRAAx] row A m T S p) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (determinant A m))) (ZT.ofNat m*signedCap T p) := by
  apply of_active _ _ _ _ _ hp
  exact .impI (TerminalLocalPower.sound A m p _ _ S hp.wk hn.wk (h.wk.impE Prf.hyp0))

theorem signed (A m T C S : PTm n) (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] sparse A m T C S) :
    Γ ⊢[PRAAx] signedBounds T C (determinant A m) S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hn] using [RationalPrimeValuation.subst_nonzero,subst_determinant]
  have hr := (h.allOpen.wk.wk.impE hi).impE hp
  simpa only [Syn.shift,subst_determinant] using bound _ _ _ _ _ hp hn hr

#print axioms signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPlaces

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix)

variable {Γ : List (Fm PTm 1)}

def localTests (z : Data) :=
  TerminalLocalPlaces.sparse (multiplicationMatrix z.F z.G z.degree) z.degree z.caps z.cutoff z.power

theorem places_of_tests (z : Data) (full : Γ ⊢[PRAAx] z.full) (tests : Γ ⊢[PRAAx] z.localTests) :
    Γ ⊢[PRAAx] z.places :=
  TerminalLocalPlaces.signed _ _ _ _ _ (z.nonzero_of_full full) tests

#print axioms places_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data
