import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPointName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoordinates
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameConjugation
import IPRADerivations.Core.BinderTactics

/-! A signed coordinate address may be written with different
positive and negative parts. The actual native value depends only
on the two signed integers at a fixed mesh denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNameCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameConjugation (pointwiseEqual equal_samples_cross)
open GaussianNameEquivalence (crossEquivalent)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiCoordinates (window_congr)
open TerminalVacuumJacobiPointName (nameF data name_at point_name subst_data)
open TerminalVacuumJacobiScheduled (coefficient phase gaussian tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_congr (N d j : PTm n) (a a' b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (ea : Γ ⊢[PRAAx] ZT.eq a a') (eb : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] ap2 nameF j (data N d a b) ≐ ap2 nameF j (data N d a' b') := by
  let E := unit j
  let r := coefficient N d E
  let p := phase N d E
  let q := gaussian N d E
  let K := succ (tail d E)
  have raw := window_congr p q N (numerator d r) (denominator r) K a a' b b' hN ea eb
  exact (name_at j N d a b).eqTrans ((qmul_congr (.eqRefl _) raw).eqTrans (name_at j N d a' b').eqSymm)

/-- Exact signed address identities can be used before or after
passing to independent observation clocks. -/
theorem name_congr (N d : PTm n) (a a' b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq a a') (eb : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (data N d a b) (data N d a' b') := by
  apply equal_samples_cross _ _ _ _ (point_name N d a b hN hd) (point_name N d a' b' hN hd)
  unfold pointwiseEqual
  ipra_enter with [hN,ea,eb] using [subst_data,ZT.subst_eq]
  let j : PTm (n+1) := var 0
  let sh := fun (z : PTm n) => Syn.shift z
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact sample_congr (sh N) (sh d) j (w a) (w a') (w b) (w b') hN ea eb

#print axioms sample_congr
#print axioms name_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNameCoordinates
