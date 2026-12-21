import IPRADerivations.Combinatorics.Behrend.BehrendShellExponents
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderOfPower
import IPRADerivations.Foundations.ChineseRemainder

/-! Represent the negatives of powers of a unit by natural numbers.
The representatives are distinct on the selected shell under an order bound.
They reduce to minus one modulo any divisor where the unit reduces to one. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Combinatorics.BehrendShellPlaces

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_entry sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord pw_one_base gcd_pos_right)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderOfPower (cop_power)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (gcd_remainder_left)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_sub' dvd_of_eq' eq_of_dvd' gcd_greatest' gcd_comm_one
    eq_one_of_dvd_one eq_one_of_coprime_dvd)
open BehrendDigitShell (shellCount shell_cardinality)
open BehrendShellExponents (exponents powers_distinct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A natural representative of `-g^e` modulo `Q`. -/
def representative (g e Q : PTm n) : PTm n := monus Q (rem (pw g e) Q)

ipra_subst representative [PTm.subst_monus,subst_ap2]

theorem representative_balance (g e Q : PTm n) (qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] representative g e Q+rem (pw g e) Q ≐ Q := by
  have bound := (LeanProofs.IPRA.div_mod_at (x := pw g e) qPos).andE₂
  exact (add_comm _ _).eqTrans (eq_add_of_le (le_of_lt bound)).eqSymm

theorem representative_unit (g e Q : PTm n)
    (gPos : Γ ⊢[PRAAx] g ≐ succ (pred g)) (qLarge : Γ ⊢[PRAAx] le two Q)
    (gCop : Γ ⊢[PRAAx] gcd g Q ≐ one) :
    Γ ⊢[PRAAx] lt (representative g e Q) Q ⋏ gcd (representative g e Q) Q ≐ one := by
  let x := pw g e
  let r := rem x Q
  let y := representative g e Q
  let d := gcd y Q
  have qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := Common.pos_of_one_le (le_trans Common.one_le_two qLarge)
  have xCop := cop_power gPos gCop qPos e
  have sum : Γ ⊢[PRAAx] y+r ≐ Q := representative_balance g e Q qPos
  have rPos : Γ ⊢[PRAAx] le one r := by
    refine .orE (zero_or_succ r) ?_ (Common.one_le_of_pos Prf.hyp0)
    have impossible := eq_one_of_coprime_dvd qPos.wk (gcd_comm_one qPos.wk xCop.wk)
      (show (r ≐ zero) :: Γ ⊢[PRAAx] dvd Q x from Prf.hyp0)
    exact not_succ_le_self one _ (le_congr (.eqRefl _) impossible qLarge.wk)
  have below : Γ ⊢[PRAAx] lt y Q :=
    le_congr (succ_eq_add_one y).eqSymm sum (add_le_add₂ (le_refl y) rPos)
  have dPos : Γ ⊢[PRAAx] d ≐ succ (pred d) := gcd_pos_right qPos
  have ds := gcd_dvd_at dPos
  have dR := dvd_sub' dPos (dvd_congr (sum.eqSymm.eqTrans (add_comm _ _)) ds.andE₂) ds.andE₁
  have dGcd := gcd_greatest' dPos dR ds.andE₂
  have rCop := (gcd_remainder_left qPos x).eqTrans xCop
  exact .andI below (eq_one_of_dvd_one dPos (dvd_congr rCop dGcd))

/-- Whenever (q) divides the full modulus and the generator is one
modulo (q), each representative has class (-1) modulo (q). -/
theorem representative_class (g e Q q : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (qDiv : Γ ⊢[PRAAx] dvd q Q) (gen : Γ ⊢[PRAAx] rem g q ≐ rem one q) :
    Γ ⊢[PRAAx] rem (representative g e Q+one) q ≐ zero := by
  let x := pw g e
  let r := rem x Q
  let y := representative g e Q
  have ru : Γ ⊢[PRAAx] rem r q ≐ rem one q :=
    (Division.rem_rem_of_mul hq hQ (eq_of_dvd' hq qDiv)).eqTrans
      ((rem_pow_congr hq gen e).eqTrans (congrAp2 remF (pw_one_base e) (.eqRefl _)))
  have adjust := rem_add_congr hq (.eqRefl (rem y q)) ru.eqSymm
  exact adjust.eqTrans ((congrAp2 remF (representative_balance g e Q hQ) (.eqRefl _)).eqTrans qDiv)

private def placeBody : PTm 2 :=
  representative (fstT (var 1)) (entry (sndT (sndT (var 1))) (var 0)) (fstT (sndT (var 1)))

/-- The list of representatives corresponding to the selected
Behrend exponents. -/
def places (N H B g Q : PTm n) : PTm n :=
  sequence placeBody (shellCount N H) (pairT g (pairT Q (exponents N H B)))

theorem length_eq (N H B g Q : PTm n) :
    Γ ⊢[PRAAx] length (places N H B g Q) ≐ shellCount N H :=
  sequence_length _ _ _

theorem length_bound (N H B g Q : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (pw H N) ((N*(H*H))*length (places N H B g Q)) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (length_eq N H B g Q).eqSymm)
    (shell_cardinality N H hN hH).andE₂

theorem place_at (N H B g Q r : PTm n) (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) :
    Γ ⊢[PRAAx] entry (places N H B g Q) r ≐ representative g (entry (exponents N H B) r) Q := by
  let es := exponents N H B
  let x := pairT g (pairT Q es)
  have base := fst_pair (Γ := Γ) g (pairT Q es)
  have p := snd_pair (Γ := Γ) g (pairT Q es)
  have modRead := (congrFst p).eqTrans (fst_pair Q es)
  have listRead := (congrSnd p).eqTrans (snd_pair Q es)
  have posRead := entry_congr listRead (.eqRefl r)
  have bodyRead : Γ ⊢[PRAAx] inst2 placeBody r x ≐ representative g (entry es r) Q := by
    simp only [placeBody,inst2,subst_representative,subst_fstT,subst_sndT,subst_entry,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    have termEq := LeanProofs.IPRA.Combinatorics.BinomialTheorem.congrPw base posRead
    exact congrMonus modRead (congrAp2 remF termEq modRead)
  exact (sequence_decode placeBody (x := x) hr).eqTrans bodyRead

/-- Distinct shell positions give distinct natural place markings.
Reduce modulo a divisor where the order of `g` is sufficiently large. -/
theorem places_distinct (N H B g Q M r s : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le H B)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (mDiv : Γ ⊢[PRAAx] dvd M Q) (gCop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (room : Γ ⊢[PRAAx] le (pw B N) (ord g M))
    (hrs : Γ ⊢[PRAAx] lt r s) (hs : Γ ⊢[PRAAx] lt s (shellCount N H)) :
    Γ ⊢[PRAAx] neg (entry (places N H B g Q) r ≐ entry (places N H B g Q) s) := by
  let a := entry (exponents N H B) r
  let b := entry (exponents N H B) s
  have hr := lt_of_lt_of_le hrs (le_of_lt hs)
  have p := place_at N H B g Q r hr
  have q := place_at N H B g Q s hs
  have balr := representative_balance g a Q hQ
  have bals := representative_balance g b Q hQ
  have div := eq_of_dvd' hM mDiv
  refine .impI ?_
  let Δ := (entry (places N H B g Q) r ≐ entry (places N H B g Q) s) :: Γ
  have eq : Δ ⊢[PRAAx] representative g a Q ≐ representative g b Q :=
    p.eqSymm.wk.eqTrans (Prf.hyp0.eqTrans q.wk)
  have remEq : Δ ⊢[PRAAx] rem (pw g a) Q ≐ rem (pw g b) Q := by
    ipra_lc natEq balr.wk - natEq bals.wk - natEq eq
  have reduce (u : PTm n) : Δ ⊢[PRAAx] rem (rem (pw g u) Q) M ≐ rem (pw g u) M :=
    Division.rem_rem_of_mul hM.wk hQ.wk div.wk
  exact .impE (powers_distinct N H B r s g M hH hB hM gCop room hrs hs).wk
    ((reduce a).eqSymm.eqTrans ((congrAp2 remF remEq (.eqRefl _)).eqTrans (reduce b)))

end LeanProofs.IPRA.Combinatorics.BehrendShellPlaces

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellPlaces
export LeanProofs.IPRA.Combinatorics.BehrendShellPlaces
  (representative subst_representative representative_balance representative_unit
   representative_class places length_eq length_bound place_at places_distinct)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellPlaces
