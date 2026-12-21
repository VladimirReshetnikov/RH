import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSamples

/-! Transfer a single integer witness from the observed joint
moment to the computed power column, budgeting the common
cofactor before the independent observations are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGeneratorCoefficients (column)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalReciprocal (power)
open RationalIntegerNormalization (normalize)
open TerminalGeneratorHankel (images)
open TerminalLatticeChart (nearInteger)

def fee (J m H : PTm n) := scalar (normalize (ZT.ofNat J) one) * (m * pw H m)
def precision (J m H D : PTm n) := (fee J m H + one) * D

ipra_subst fee
ipra_subst precision

theorem positive (J m H D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (precision J m H D) :=
  Common.one_le_mul _ _ (le_add_left _ _) hd

export LeanProofs.IPRA.Analysis.GaussianRationalNearestInteger (closer)

theorem transferred (J B Y Z m i j H D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H)
    (e : Γ ⊢[PRAAx] matched B Y Z m j (precision J m H D))
    (h : Γ ⊢[PRAAx] nearInteger (scaled J (joint B Y m i j)) (precision J m H D)) :
    Γ ⊢[PRAAx] nearInteger (scaled J (moment B Z m i)) D := by
  have hr := positive J m H D hd
  have d := joint_error _ _ _ _ _ _ _ _ hi hH hr hb e
  exact closer _ _ _ _ hd (multiply_error _ _ _ _ _ _ hr (bound _) d) h

def observed (J B Y m j R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ nearInteger
    (scaled (Syn.shift J) (joint (Syn.shift B) (Syn.shift Y) (Syn.shift m) (var 0) (Syn.shift j)))
    (Syn.shift R))

ipra_subst observed [Syn.subst_shift,Syn.shift_subst]

theorem observed_row (p B Y Z m j H D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H)
    (e : Γ ⊢[PRAAx] matched B Y Z m j (precision (cofactor p (spacing Z m)) m H D))
    (h : Γ ⊢[PRAAx] observed (cofactor p (spacing Z m)) B Y m j
      (precision (cofactor p (spacing Z m)) m H D)) :
    Γ ⊢[PRAAx] integerRow p B Z m D := by
  unfold integerRow
  ipra_enter [hi] with [hH,hd,hb,e,h]
  ipra_scope i sh Δ shifting [B,Y,Z,m,j,H,D]
  ipra_specialize h at i as a with [hi] using [observed]
  exact transferred _ _ _ _ _ _ _ _ _ hi hH hd hb e a

#print axioms observed_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
