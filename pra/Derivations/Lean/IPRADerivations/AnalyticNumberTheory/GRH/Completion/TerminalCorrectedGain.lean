import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain

/-! Repeat the original prime gains and debit a separate signed
correction at each prime. The correction pays for the index,
auxiliary denominators and the change of volume. Its sign is
unrestricted. The same rows determine the finite place tests
and the logarithmic sum. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalPrimeProductHeight (signedCap signedBounds)
open RationalPrimeValuation (value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainCopies (copies repeated)
open TerminalGainFold (weighted)
open TerminalGainTable (table initial padding subst_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tests (a E : ZB) (c : PTm 1) (q S m N C x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    ((lt (var 0) (Syn.shift N) ⟶
      zle (-(ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))
        (ZT.ofNat (Syn.shift m)*(E.val (var 0) (Syn.shift x)-
          ZT.ofNat (scalarAt c (Syn.shift x))*a.val (var 0) (Syn.shift x)))) ⋏
     (le (Syn.shift N) (var 0) ⟶
      zle (ZT.ofNat zero) (value (var 0) (Syn.shift q)))))

theorem active (a E : ZB) (c : PTm 1) (p N C x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p N) (h : Γ ⊢[PRAAx] le N C) :
    Γ ⊢[PRAAx] ZT.eq (signedCap (table (net a E c) N C x) p)
      (E.val p x-ZT.ofNat (scalarAt c x)*a.val p x) := by
  have r := initial (net a E c) N C p x hi h
  apply ZT.derive
  rw [ZT.toZ_sub]
  have f := ZT.toZ_eq (net_at (Γ := Γ) a E c p x)
  rw [ZT.toZ_sub] at f
  simp only [ZT.toZ,ZB.val] at f ⊢
  rw [natEq r.andE₁,natEq r.andE₂]
  linear_combination -f

theorem signed (a E : ZB) (c : PTm 1) (q S m N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (h : Γ ⊢[PRAAx] tests a E c q S m N C x) :
    Γ ⊢[PRAAx] signedBounds (table (net a E c) N C x) C q S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hN] using [subst_table]
  ipra_scope p sh Δ shifting [q,S,m,N,C,x]
  have test := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_cases (lt_or_le p N') as [early,late] with [hi,hN,test]
  · have eq := active a E c p N' C' x' early hN
    exact zle_congr rfl (by
      rw [ZT.toZ_mul,ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq eq).symm) (test.andE₁.impE early)
  · have eq := padding (net a E c) N' C' p x' hi late
    have pos := test.andE₂.impE late
    have zeroCap : (le N' p :: Δ) ⊢[PRAAx] ZT.eq (signedCap (table (net a E c) N' C' x') p) (ZT.ofNat zero) := by
      apply ZT.derive
      unfold ZT.toZ
      rw [natEq eq.andE₁,natEq eq.andE₂]
      rfl
    have v : (le N' p :: Δ) ⊢[PRAAx] zle (-(ZT.ofNat S'*value p q')) (ZT.ofNat m'*ZT.ofNat zero) := by
      ipra_zle 𝔞 S'*zsl pos
    exact zle_congr rfl (by
      rw [ZT.toZ_mul,ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq zeroCap).symm) v

#print axioms aggregate
#print axioms signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain
