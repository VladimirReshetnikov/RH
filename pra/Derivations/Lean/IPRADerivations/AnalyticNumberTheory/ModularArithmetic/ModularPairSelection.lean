import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.Foundations.BoundedPairPrefix

/-! # Selecting a bounded table by a linear congruence

For each slope d solving a d + b ≡ c, a table lists a fixed graph
on M residues and an extra pair (y,c). If every such table contains
at most M distinct pairs, the extra pair lies on the graph. The
tables themselves may vary with d. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M a b c y z w p k : PTm n}

def pairTable (B L V : PTm 2) (M z w y c : PTm n) :=
  le (size (joint B L) (succ M) z) M ⋏
  Fm.all (lt (var 0) (Syn.shift M) ⟶ inst2 L (var 0) (Syn.shift z) ≐ var 0) ⋏
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    inst2 B (var 0) (Syn.shift z) ≐ inst2 V (var 0) (Syn.shift w)) ⋏
  (inst2 B M z ≐ y) ⋏ (inst2 L M z ≐ rem c M)
ipra_subst pairTable [subst_size,subst_inst2,rem,subst_ap2]

def matchingTables (B L V : PTm 2) (M z w y a b c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    (rem (Syn.shift a * var 0 + Syn.shift b) (Syn.shift M) ≐ rem (Syn.shift c) (Syn.shift M)) ⟶
    pairTable B L V (Syn.shift M) (pairT (var 0) (Syn.shift z)) (Syn.shift w) (Syn.shift y) (Syn.shift c))
ipra_subst matchingTables [subst_pairTable,subst_pairT,rem,subst_ap2]

theorem selected_value (B L V : PTm 2) (hm : Γ ⊢[PRAAx] le two M)
    (unit : Γ ⊢[PRAAx] gcd a M ≐ one) (off : Γ ⊢[PRAAx] dvd M b)
    (tables : Γ ⊢[PRAAx] matchingTables B L V M z w y a b c) :
    Γ ⊢[PRAAx] y ≐ inst2 V (rem c M) w := by
  let d := PowerResidue.res a M c
  have hd : Γ ⊢[PRAAx] lt d M := PowerResidue.res_lt hm
  have eq : Γ ⊢[PRAAx] rem (a*d+b) M ≐ rem c M :=
    (rem_add_of_dvd _ off).eqTrans (PowerResidue.res_spec hm unit)
  have row : Γ ⊢[PRAAx] pairTable B L V M (pairT d z) w y c := by
    ipra_elim tables at d with [hd,eq] using [matchingTables,subst_pairTable,subst_pairT,rem,subst_ap2]
  unfold pairTable at row
  ipra_rcases row as ⟨cap,back,values,left,right⟩
  exact left.eqSymm.eqTrans ((appended_pair cap back values).andE₂.eqTrans
    (congrInst2 V right (.eqRefl _)))

theorem selected_prime_power_value (B L V : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (unit : Γ ⊢[PRAAx] neg (dvd p a)) (off : Γ ⊢[PRAAx] dvd (pw p k) b)
    (tables : Γ ⊢[PRAAx] matchingTables B L V (pw p k) z w y a b c) :
    Γ ⊢[PRAAx] y ≐ inst2 V (rem c (pw p k)) w := by
  have cop := Euler.cop_comm' hp.andE₁ (gcd_prime hp unit)
  exact selected_value B L V (le_trans hp.andE₁ (le_base_pw hk))
    (Totient.coprime_pow (Euler.pos_of_cop hp.andE₁ cop) cop k) off tables

#print axioms subst_pairTable
#print axioms subst_matchingTables
#print axioms selected_value
#print axioms selected_prime_power_value

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
