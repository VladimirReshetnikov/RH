import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerExtension

/-! Verify all residue tests at a maximizing fixer. On the two
axes no stabilizer information is needed. Elsewhere use the two
extensions, for the vector and for the dual vector. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerTests

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadMinorBudget (allowance)
open SpreadFixerExtension (child peak cap pay subst_child subst_peak subst_cap)
open SpreadFixerTranslation (extend)
open SpreadFixerOrbit (weight values data program certificate subst_data subst_program)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveOrbit (size orbit subst_size)
open SpreadResidueAxes (query off subst_off)
open SpreadResidueMean (array)
open SpreadResidueCount (regular)
open SpreadResidueDeterminant (line tests subst_line)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pair (p f rank a e D X Y : PTm 2) (I G N q y z i t : PTm n) :=
  orbit p D X Y G N q y t ⋏ child f rank a X I G z i t ⋏ child f rank e Y I G z i t

def away (p f rank a e D X Y : PTm 2) (I G N q y z i u b v : PTm n) :=
  neg (zero ≐ b) ⟶ neg (zero ≐ v) ⟶ pair p f rank a e D X Y I G N q y z i (query b v u)

def sample (p f rank a e D X Y K : PTm 2) (I G M N q y z i u b : PTm n) : Fm PTm n :=
  regular (array D X Y) K G M q (pairT b u) ⋏
    .all (lt (var 0) (Syn.shift M) ⟶ away p f rank a e D X Y
      (Syn.shift I) (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift y)
      (Syn.shift z) (Syn.shift i) (Syn.shift u) (Syn.shift b) (var 0))

def packet (p f rank a e D X Y K : PTm 2) (I G M N q y z i u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ sample p f rank a e D X Y K
    (Syn.shift I) (Syn.shift G) (Syn.shift M) (Syn.shift N) (Syn.shift q)
    (Syn.shift y) (Syn.shift z) (Syn.shift i) (Syn.shift u) (var 0))

ipra_subst pair
ipra_subst away
ipra_subst sample [Syn.subst_shift,Syn.shift_subst]
ipra_subst packet [Syn.subst_shift,Syn.shift_subst]

variable (C : Coordinates) (T : PTm 3) (p inv U f c rank a e D X Y K : PTm 2)
  (I G L d y R z i J b k M N q u : PTm n)
  (prog : Γ ⊢[PRAAx] program C T p inv U f c G L d y R (pairT i z) J)
  (hb : Γ ⊢[PRAAx] le one b)
  (sel : Γ ⊢[PRAAx] i ≐ peak (coefficient C) f rank I G b k y z)

include prog hb sel

theorem at_first (t : PTm n) (h : Γ ⊢[PRAAx] sample p f rank a e D X Y K I G M N q y z i u t) :
    Γ ⊢[PRAAx] line (values C c) (extend p) (weight C f) D X Y K G M N q (J*size L)
      (data L d y (pairT i z)) (pairT y (pairT i z)) u (cap (coefficient C) f G b k y z i) t := by
  refine .andI h.andE₁ ?_
  ipra_enter [hv] with [prog,hb,sel] using
    [subst_off,subst_size,subst_data,subst_program,subst_peak,subst_cap]
  refine .impI (.impI ?_)
  have s := h.andE₂.allOpen.wk.impE hv
  have r := (s.wk.wk.impE Prf.hyp0.wk).impE Prf.hyp0
  exact .andI (certificate C T p inv U f c D X Y _ _ _ _ _ _ _ _ _ _ prog.wk.wk r.andE₁)
    (.andI (pay (coefficient C) f rank a X _ _ _ _ _ _ _ _ hb.wk.wk sel.wk.wk r.andE₂.andE₁)
      (pay (coefficient C) f rank e Y _ _ _ _ _ _ _ _ hb.wk.wk sel.wk.wk r.andE₂.andE₂))

theorem verified (h : Γ ⊢[PRAAx] packet p f rank a e D X Y K I G M N q y z i u) :
    Γ ⊢[PRAAx] tests (values C c) (extend p) (weight C f) D X Y K G M N q (J*size L)
      (data L d y (pairT i z)) (pairT y (pairT i z)) u (cap (coefficient C) f G b k y z i) := by
  unfold tests
  ipra_enter [ht] with [prog,hb,sel] using
    [subst_line,subst_size,subst_data,subst_program,subst_peak,subst_cap]
  exact at_first C T p inv U f c rank a e D X Y K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    prog hb sel _ (h.allOpen.wk.impE ht)

#print axioms verified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerTests
