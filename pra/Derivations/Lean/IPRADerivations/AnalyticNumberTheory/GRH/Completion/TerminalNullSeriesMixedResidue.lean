import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedReplay
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! For sparse Kronecker weights the missing-partner condition can
be tested on the residue classes of the original variable degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def isolatedDegree (q X h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ rem (var 0) (Syn.shift q) ≐ rem (Syn.shift k) (Syn.shift q) ⟶
    absentDegree (Syn.shift X) (Syn.shift h) (var 0))
ipra_subst isolatedDegree [Syn.subst_shift,Syn.shift_subst]

theorem complement_residue (q k d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] le d k)
    (m : Γ ⊢[PRAAx] dvd q d) :
    Γ ⊢[PRAAx] rem (monus k d) q ≐ rem k q := by
  have a : Γ ⊢[PRAAx] rem zero q ≐ rem d q := (rem_zero q).eqTrans (Prf.eqSymm m)
  exact (congrAp2 remF (zero_add _).eqSymm (.eqRefl _)).eqTrans
    ((rem_add_congr hq a (.eqRefl _)).eqTrans (congrAp2 remF (eq_add_of_le hd).eqSymm (.eqRefl _)))

theorem isolated_no_partner (p e X h k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hiso : Γ ⊢[PRAAx] isolatedDegree (pw p e) X h k) :
    Γ ⊢[PRAAx] noPartner p e X h k := by
  unfold noPartner
  ipra_enter [hd,low,m] with [hp,hiso] using [Fermat.subst_prime,subst_isolatedDegree,subst_absentDegree]
  ipra_scope d sh Δ shifting [p,e,k]
  have q := Common.pos_pw (Common.pos_of_two_le hp.andE₁) e'
  have t := complement_residue _ _ _ q (le_of_lt hd) m
  have pos := le_trans (Common.one_le_of_pos q) low
  have early : Δ ⊢[PRAAx] lt (monus k' d) k' :=
    le_congr (by ipra_ring) (eq_add_of_le (le_of_lt hd)).eqSymm
      (add_le_add_right (monus k' d) pos)
  have a := hiso.allE (monus k' d)
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,rem,subst_ap2,subst_absentDegree,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at a
  exact (a.impE early).impE t

#print axioms complement_residue
#print axioms isolated_no_partner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
