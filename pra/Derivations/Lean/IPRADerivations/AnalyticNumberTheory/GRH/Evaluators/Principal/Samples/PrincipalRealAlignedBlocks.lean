import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftPrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPower
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalIntegerNormalization

/-! The real mass on a full q-block is bracketed by φ(q) times
the two endpoint weights. Comparison with the unrestricted real mass
then has an error proportional to the actual drop across the block. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAlignedBlocks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiPower (per_sum)
open PrincipalRealAxisHead (mass mass_succ subst_mass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def count (q H : PTm n) : PTm n := ap2 (sumF totBody) (succ H) q
ipra_subst count [PTm.subst_succ,subst_ap2]

private theorem count_succ (q H : PTm n) :
    Γ ⊢[PRAAx] count q (succ H) ≐ count q H+eqb (gcd (succ H) q) one := by
  unfold count
  rw [← inst2_tot]
  exact sum_succ totBody _ q

private theorem aligned_count (q t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] count q (q*t) ≐ t*phi q+eqb q one := by
  unfold count
  have row := sum_succ (Γ := Γ) totBody (q*t) q
  change Γ ⊢[PRAAx] ap2 (sumF totBody) (succ (q*t)) q ≐ ap2 (sumF totBody) (q*t) q+inst2 totBody (q*t) q at row
  rw [inst2_tot] at row
  exact row.eqTrans (congrAdd (per_sum (Common.pos_of_one_le hq) t)
    (LeanProofs.IPRA.AnalyticNumberTheory.Euler.congrEqb (RationalIntegerNormalization.gcd_multiple t q hq) (.eqRefl one)))

private def bracket (q K a b T H U V : PTm n) : Fm PTm n :=
  let X := mass q K a b T
  let Y := mass q K a b H
  let C := count q T
  let E := count q H
  le (X+E*V) (Y+C*V) ⋏ le (Y+C*U) (X+E*U)

ipra_subst bracket [Fm.subst_and,subst_le,PTm.subst_add,PTm.subst_mul,subst_count,subst_mass]

private theorem at_index (q K a b T H I U V : PTm n) (e : Γ ⊢[PRAAx] H ≐ I)
    (prev : Γ ⊢[PRAAx] bracket q K a b T H U V) : Γ ⊢[PRAAx] bracket q K a b T I U V := by
  have em : Γ ⊢[PRAAx] mass q K a b H ≐ mass q K a b I := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_mass]
  have ec := congrAp2 (sumF totBody) (congrSucc e) (.eqRefl q)
  exact .andI (le_congr (congrAdd (.eqRefl _) (congrMul ec (.eqRefl _))) (congrAdd em (.eqRefl _)) prev.andE₁)
    (le_congr (congrAdd em (.eqRefl _)) (congrAdd (.eqRefl _) (congrMul ec (.eqRefl _))) prev.andE₂)

private theorem step (q K a b T H U V : PTm n) (top : Γ ⊢[PRAAx] le (rootWeight K a b (succ H)) U)
    (bot : Γ ⊢[PRAAx] le V (rootWeight K a b (succ H))) (prev : Γ ⊢[PRAAx] bracket q K a b T H U V) :
    Γ ⊢[PRAAx] bracket q K a b T (succ H) U V := by
  have er := natEq (mass_succ (Γ := Γ) q K a b H)
  have ec := natEq (count_succ (Γ := Γ) q H)
  let Z := eqb (gcd (succ H) q) one
  unfold bracket at prev ⊢
  exact .andI (by
    ipra_le sl prev.andE₁+𝔞 Z*sl bot using
      dsimp only [Z] at *
      rw [er,ec]
      ring) (by
    ipra_le sl prev.andE₂+𝔞 Z*sl top using
      dsimp only [Z] at *
      rw [er,ec]
      ring)

private theorem interval (q K a b T N : PTm n) :
    Γ ⊢[PRAAx] bracket q K a b T (T+N) (rootWeight K a b T) (rootWeight K a b (T+N)) := by
  let sh (x : PTm n) := Syn.shift x
  let U := rootWeight K a b T
  let V := rootWeight K a b (T+N)
  have all : Γ ⊢[PRAAx] .all (le (var 0) (sh N) ⟶
      bracket (sh q) (sh K) (sh a) (sh b) (sh T) (sh T+var 0) (sh U) (sh V)) := by
    ipra_qfind (by simp [bracket,le,Fm.QF]) [sh,subst_le,subst_bracket,PTm.subst_add]
    · exact .impI (at_index _ _ _ _ T T _ _ _ (add_zero T).eqSymm (.andI (le_refl _) (le_refl _)))
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) (sh N) :: (le i (sh N) ⟶ bracket (sh q) (sh K) (sh a) (sh b) (sh T)
        (sh T+i) (sh U) (sh V)) :: Γ.map Fm.shift
      have inside : Δ ⊢[PRAAx] le (succ i) (sh N) := Prf.hyp0
      have ih := Prf.impE Prf.hyp1 (le_trans (le_succ_self _) inside)
      have e := add_succ (Γ := Δ) (sh T) i
      have low := rw_anti (sh K) (sh a) (sh b)
        (le_congr e (.eqRefl _) (add_le_add_left (sh T) inside))
      have high := rw_anti (sh K) (sh a) (sh b)
        (le_trans (le_add_right (sh T) i) (le_succ_self (Γ := Δ) _))
      apply at_index _ _ _ _ _ _ _ _ _ e.eqSymm
      apply step _ _ _ _ _ _ _ _ _ _ ih
      · simpa only [Δ,sh,U,V,Syn.shift,subst_rootWeight,PTm.subst_add] using high
      · simpa only [Δ,sh,U,V,Syn.shift,subst_rootWeight,PTm.subst_add] using low
  have out : Γ ⊢[PRAAx] le N N ⟶ bracket q K a b T (T+N) U V := by
    ipra_simpa_inst [sh,Fm.subst_imp,subst_le,subst_bracket,PTm.subst_add] using all.allE N
  exact .impE out (le_refl _)

/-- A complete block has exactly φ(q) weighted rows, each bounded
between the weights at its two endpoints. -/
theorem block (q K a b t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let T := q*t
    let H := q*succ t
    let U := rootWeight K a b T
    let V := rootWeight K a b H
    let X := mass q K a b T
    let Y := mass q K a b H
    Γ ⊢[PRAAx] le (X+phi q*V) Y ⋏ le Y (X+phi q*U) := by
  intro T H U V X Y
  have e : Γ ⊢[PRAAx] T+q ≐ H := by dsimp only [T,H]; ipra_ring
  have f : Γ ⊢[PRAAx] rootWeight K a b (T+q) ≐ V := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_rootWeight]
  have h := at_index q K a b T (T+q) H U (rootWeight K a b (T+q)) e (interval q K a b T q)
  have i := natEq (aligned_count q t hq)
  have j := natEq (aligned_count q (succ t) hq)
  have w := natEq f
  unfold bracket at h
  refine .andI ?_ ?_
  · ipra_le sl h.andE₁ using
      try dsimp only [T,H,X,Y,U,V] at *
      try ipra_simps
      rw [i,j,w]
      ring
  · ipra_le sl h.andE₂ using
      try dsimp only [T,H,X,Y,U,V] at *
      try ipra_simps
      rw [i,j]
      ring


private theorem unit_count (H : PTm n) : Γ ⊢[PRAAx] count one H ≐ succ H :=
  (congrAp2 (sumF totBody) (congrSucc (one_mul H).eqSymm) (.eqRefl _)).eqTrans
    ((aligned_count one H (le_refl _)).eqTrans
      ((congrAdd (congrMul (.eqRefl _) LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.phi_one)
        (eqb_of_eq (.eqRefl one))).eqTrans (by ipra_ring)))

private def centered (q K a b T H : PTm n) : Fm PTm n :=
  let X := q*mass q K a b H+phi q*mass one K a b T
  let Y := q*mass q K a b T+phi q*mass one K a b H
  let U := q*phi q*rootWeight K a b T
  let V := q*phi q*rootWeight K a b H
  le (X+V) (Y+U) ⋏ le (Y+V) (X+U)

ipra_subst centered [Fm.subst_and,subst_le,PTm.subst_add,PTm.subst_mul,subst_mass,subst_rootWeight,
  phi,subst_ap2,one,PTm.subst_succ,PTm.subst_zero]

private theorem centered_block (q K a b t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] centered q K a b (q*t) (q*succ t) := by
  let T := q*t
  let H := q*succ t
  let U := rootWeight K a b T
  let V := rootWeight K a b H
  have e : Γ ⊢[PRAAx] T+q ≐ H := by dsimp only [T,H]; ipra_ring
  have f : Γ ⊢[PRAAx] rootWeight K a b (T+q) ≐ V := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_rootWeight]
  have z := at_index one K a b T (T+q) H U (rootWeight K a b (T+q)) e (interval one K a b T q)
  have y := block q K a b t hq
  have i := natEq (unit_count (Γ := Γ) T)
  have j := natEq (unit_count (Γ := Γ) H)
  have w := natEq f
  unfold bracket at z
  unfold centered
  refine .andI ?_ ?_
  · ipra_le 𝔞 q*sl y.andE₂+𝔞 (phi q)*sl z.andE₁ using
      try dsimp only [T,H,U,V] at *
      try ipra_simps
      rw [i,j,w]
      try ipra_simps
      ring
  · ipra_le 𝔞 q*sl y.andE₁+𝔞 (phi q)*sl z.andE₂ using
      try dsimp only [T,H,U,V] at *
      try ipra_simps
      rw [i,j]
      try ipra_simps
      ring

private theorem centered_at (q K a b T H I : PTm n) (e : Γ ⊢[PRAAx] H ≐ I)
    (h : Γ ⊢[PRAAx] centered q K a b T H) : Γ ⊢[PRAAx] centered q K a b T I := by
  have massAt (r : PTm n) : Γ ⊢[PRAAx] mass r K a b H ≐ mass r K a b I := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl r,.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_mass]
  have rootAt : Γ ⊢[PRAAx] rootWeight K a b H ≐ rootWeight K a b I := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_rootWeight]
  have x := congrAdd (congrMul (.eqRefl q) (massAt q)) (.eqRefl (phi q*mass one K a b T))
  have y := congrAdd (.eqRefl (q*mass q K a b T)) (congrMul (.eqRefl (phi q)) (massAt one))
  have v := congrMul (.eqRefl (q*phi q)) rootAt
  exact .andI (le_congr (congrAdd x v) (congrAdd y (.eqRefl _)) h.andE₁)
    (le_congr (congrAdd y v) (congrAdd x (.eqRefl _)) h.andE₂)

private theorem join (q K a b T M H : PTm n) (first : Γ ⊢[PRAAx] centered q K a b T M)
    (last : Γ ⊢[PRAAx] centered q K a b M H) : Γ ⊢[PRAAx] centered q K a b T H := by
  unfold centered at first last ⊢
  exact .andI (by ipra_le sl first.andE₁+sl last.andE₁) (by ipra_le sl first.andE₂+sl last.andE₂)

/-- On any consecutive collection of complete blocks, the discrepancy
relative to φ(q)/q times the full weighted mass is bounded only by
the drop of the real weight across its two endpoints. -/
theorem between (q K a b t h : PTm n) (hq : Γ ⊢[PRAAx] le one q) (th : Γ ⊢[PRAAx] le t h) :
    let T := q*t
    let H := q*h
    let X := q*mass q K a b H+phi q*mass one K a b T
    let Y := q*mass q K a b T+phi q*mass one K a b H
    let U := q*phi q*rootWeight K a b T
    let V := q*phi q*rootWeight K a b H
    Γ ⊢[PRAAx] le (X+V) (Y+U) ⋏ le (Y+V) (X+U) := by
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (centered (sh q) (sh K) (sh a) (sh b) (sh q*sh t) (sh q*(sh t+var 0))) := by
    ipra_qfind (by simp [centered,le,Fm.QF]) [sh,subst_centered,PTm.subst_add,PTm.subst_mul]
    · exact centered_at q K a b (q*t) (q*t) _ (congrMul (.eqRefl q) (add_zero t).eqSymm)
        (.andI (le_refl _) (le_refl _))
    · let i : PTm (n+1) := var 0
      let Δ := centered (sh q) (sh K) (sh a) (sh b) (sh q*sh t) (sh q*(sh t+i)) :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] centered (sh q) (sh K) (sh a) (sh b) (sh q*sh t) (sh q*(sh t+i)) := Prf.hyp0
      have side := centered_block (Γ := Δ) (sh q) (sh K) (sh a) (sh b) (sh t+i) (Order.shift_one_le hq).wk
      exact centered_at _ _ _ _ _ _ _ (congrMul (.eqRefl (sh q)) (add_succ (sh t) i).eqSymm)
        (join _ _ _ _ _ _ _ ih side)
  have h' : Γ ⊢[PRAAx] centered q K a b (q*t) (q*(t+monus h t)) := by
    ipra_simpa_inst [sh,subst_centered,PTm.subst_add,PTm.subst_mul] using all.allE (monus h t)
  exact centered_at _ _ _ _ _ _ _ (congrMul (.eqRefl q) (eq_add_of_le th).eqSymm) h'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAlignedBlocks
