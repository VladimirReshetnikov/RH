import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourcePackets

/-! # Response tests before the supplemental columns are chosen

The grid point and the price are parameters. For each class, test its
template and the same template with its coefficient addresses redirected.
Both tests are independent of the list of supplemental columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (short)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (select_one)
open TerminalLatticeSource (observed subst_observed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F U T W D m u c b k G X H r v i : PTm n}

def templateAt (E U A m b k G X z H : PTm n) :=
  projectorAt U A m G z ⋏ energyAt E U A m b k G X z H

def pairAt (E U T W D m c b k G X z H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    let A := entry (Syn.shift T) (var 0)
    let test := fun Y => templateAt (Syn.shift E) (Syn.shift U) Y (Syn.shift m) (Syn.shift b)
      (Syn.shift k) (Syn.shift G) (Syn.shift X) (Syn.shift z) (Syn.shift H)
    test (mirror (Syn.shift W) (Syn.shift D) A (Syn.shift k) (Syn.shift G) (Syn.shift X)) ⋏ test A)

def templateTests (E F U T W D m u c b k G X H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    pairAt (Syn.shift E) (Syn.shift U) (Syn.shift T) (Syn.shift W) (Syn.shift D) (Syn.shift m)
      (Syn.shift c) (Syn.shift b) (Syn.shift k) (Syn.shift G) (Syn.shift X)
      (entry (observed (Syn.shift F) (Syn.shift m) (Syn.shift u)) (var 0)) (Syn.shift H))

ipra_subst templateAt [subst_projectorAt,subst_energyAt]
ipra_subst pairAt [Syn.subst_shift,Syn.shift_subst,subst_templateAt,subst_mirror,subst_entry]
ipra_subst templateTests [Syn.subst_shift,Syn.shift_subst,subst_pairAt,subst_entry,subst_observed]

theorem first_templates (I Z w W D T k G X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i c) (hr : Γ ⊢[PRAAx] le one r) (hv : Γ ⊢[PRAAx] le r v) :
    let Q := ColumnDictionary.assemble T I Z c v r w
    let R := reflectedPackets W D Q c v k G X r
    Γ ⊢[PRAAx] cell R i zero ≐ mirror W D (entry T i) k G X ⋏ cell Q i zero ≐ entry T i := by
  intro Q R
  have pos : Γ ⊢[PRAAx] lt zero v := le_trans hr hv
  have e := ColumnDictionary.template T I Z w hi pos (show Γ ⊢[PRAAx] lt zero r from hr)
  refine .andI ((reflected_at W D Q k G X r hi pos).eqTrans
    ((select_one _ _ _ (short _ _ hr)).eqTrans ?_)) e
  ipra_rw [e] using [subst_mirror]

theorem template_congr {A B z : PTm n} (e : Γ ⊢[PRAAx] A ≐ B)
    (h : Γ ⊢[PRAAx] templateAt E U B m b k G X z H) :
    Γ ⊢[PRAAx] templateAt E U A m b k G X z H := by
  ipra_rw [e] using [subst_templateAt]
  exact h

theorem template_pair (I Z w : PTm n) {z : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hv : Γ ⊢[PRAAx] le r v)
    (h : Γ ⊢[PRAAx] pairAt E U T W D m c b k G X z H) :
    let Q := ColumnDictionary.assemble T I Z c v r w
    let R := reflectedPackets W D Q c v k G X r
    let test := fun P => polynomialTests E U P m c b k G X z H
    Γ ⊢[PRAAx] test R ⋏ test Q := by
  intro Q R test
  refine .andI ?_ ?_
  all_goals
    unfold test polynomialTests
    ipra_enter [hi] with [hr,hv,h] using [Q,R,ColumnDictionary.subst_assemble,subst_reflectedPackets,
      subst_pairAt,subst_projectorAt,subst_energyAt,subst_cell]
    ipra_scope i sh Δ shifting [I,Z,w,W,D,T,k,G,X]
    have e := first_templates I' Z' w' W' D' T' k' G' X' hi hr hv
    ipra_specialize h at i as a with [hi] using [pairAt,subst_templateAt,subst_mirror,subst_entry]
  · exact template_congr e.andE₁ a.andE₁
  · exact template_congr e.andE₂ a.andE₂

theorem responses_of_templates (I Z w : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hv : Γ ⊢[PRAAx] le r v)
    (h : Γ ⊢[PRAAx] templateTests E F U T W D m u c b k G X H) :
    let Q := ColumnDictionary.assemble T I Z c v r w
    let R := reflectedPackets W D Q c v k G X r
    let test := fun P => responses E F U P m u c b k G X H
    Γ ⊢[PRAAx] test R ⋏ test Q := by
  intro Q R test
  refine .andI ?_ ?_
  all_goals
    unfold test responses
    ipra_enter [hi] with [hr,hv,h] using [Q,R,ColumnDictionary.subst_assemble,subst_reflectedPackets,
      subst_templateTests,subst_polynomialTests,subst_entry,subst_observed]
    ipra_scope i sh Δ shifting [I,Z,w]
    ipra_specialize h at i as a with [hi] using [templateTests,subst_pairAt,subst_entry,subst_observed]
    have both := template_pair I' Z' w' hr hv a
  · exact both.andE₁
  · exact both.andE₂

#print axioms first_templates
#print axioms template_pair
#print axioms responses_of_templates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
