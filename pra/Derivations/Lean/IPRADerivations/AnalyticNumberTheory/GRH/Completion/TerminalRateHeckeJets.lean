import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetLower

/-! # The jet debit of a main pair

The row at a place is the negative weight c less the half-rank z.
Use the lower endpoint of the main-pair weight interval, then sum
the actual jet prices over marked and unmarked places separately.
The argument does not require c to be constant in either class. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open TerminalGainArchJetRowFold (cost data subst_jet subst_data)
open TerminalGainArchScaledJet (jet)
open private read from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftWeight (w j r : PTm n) := w+j*(two*pw r (num 8))+pw r (num 8)

ipra_subst liftWeight

def weightFloor (c : PTm 2) (H x w j r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    le (liftWeight (Syn.shift w) (Syn.shift j) (Syn.shift r)+Syn.shift r)
      (inst2 c (var 0) (Syn.shift x)+num 5*Syn.shift r))

ipra_subst weightFloor [Syn.subst_shift,Syn.shift_subst,subst_liftWeight]

theorem row_floor {c z w j r : PTm n} (hr : Γ ⊢[PRAAx] le (num 5) r)
    (hz : Γ ⊢[PRAAx] le z r)
    (low : Γ ⊢[PRAAx] le (liftWeight w j r+r) (c+num 5*r)) :
    Γ ⊢[PRAAx] le w (monus c z) := by
  have gap : Γ ⊢[PRAAx] le (num 5*r) (pw r (num 8)) :=
    le_trans (le_congr (.eqRefl _) (Common.pw_two r).eqSymm (mul_le_mul_right r hr))
      (pw_le_pw_exp (le_trans (by ipra_le!) hr) (by ipra_le!))
  ipra_le! with [gap,hz,low,Common.le_add_monus c z] using [liftWeight]

def degrees (c : PTm 2) : PTm 2 := monus (inst2 c (var 0) (sndT (var 1))) (fstT (var 1))

theorem degree_at (c : PTm 2) (i z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (degrees c) i (pairT z x) ≐ monus (inst2 c i x) z := by
  ipra_eval [degrees,subst_inst2]
  change Γ ⊢[PRAAx] monus (inst2 c i (sndT (pairT z x))) z ≐ _
  ipra_rw [snd_pair z x] using [subst_inst2]

def placeJets (c : PTm 2) (H x z M L E V : PTm n) :=
  ap2 (sumF (cost (degrees c))) H (data M L E V (pairT z x))

ipra_subst placeJets [subst_data,subst_ap2]

theorem place_jets {c : PTm 2} {H x w j r z : PTm n} (M L E V : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 5) r) (hz : Γ ⊢[PRAAx] le z r)
    (low : Γ ⊢[PRAAx] weightFloor c H x w j r) :
    Γ ⊢[PRAAx] le (H*jet M L E V w) (placeJets c H x z M L E V) := by
  apply uniform_bound_le_sum
  ipra_enter [hi] with [hr,hz] using [subst_jet,subst_data]
  ipra_scope i sh Δ shifting [x,z,M,L,E,V,w]
  have l := low.allOpen.wk.impE hi
  simp only [Syn.shift] at l
  have h := le_congr (.eqRefl _) (degree_at c i z' x').eqSymm (row_floor hr hz l)
  exact le_congr (.eqRefl _) (read (degrees c) M' L' E' V' (pairT z' x') i).eqSymm
    (TerminalRateJetLower.mono M' L' E' V' w' _ h)

def mainJets (c d : PTm 2) (u f x z M L E V : PTm n) :=
  placeJets c u x z M L E V+placeJets d (monus f u) x z M L E V

ipra_subst mainJets [subst_placeJets]

theorem main_jets {c d : PTm 2} {u f x b w j r z : PTm n} (M L E V : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 5) r) (hz : Γ ⊢[PRAAx] le z r)
    (marked : Γ ⊢[PRAAx] weightFloor c u x b j r)
    (rest : Γ ⊢[PRAAx] weightFloor d (monus f u) x w j r) :
    Γ ⊢[PRAAx] le (u*jet M L E V b+monus f u*jet M L E V w)
      (mainJets c d u f x z M L E V) :=
  add_le_add₂ (place_jets M L E V hr hz marked) (place_jets M L E V hr hz rest)

#print axioms row_floor
#print axioms degree_at
#print axioms place_jets
#print axioms main_jets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
