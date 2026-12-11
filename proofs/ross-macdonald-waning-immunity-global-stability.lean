import Mathlib
import Statements.«ross-macdonald-waning-immunity-global-stability»

/-!
# Global asymptotic stability of the positive equilibrium

This proof targets the statement of pull request 38. The definitions of the state,
the vector field and the two stability properties come from the imported statement.

The essential step is a piecewise entropy correction F(v,d) + G(d). In normalized
coordinates H = 1+A+d is positive even for unrestricted interior initial conditions.
The residual estimate uses the identity H = x+k*y+(A-k)*(1+v), together with the
coupled equations for v and d. Two scalar errors decay independently whenever
they occur. A small quadratic term in v and weighted absolute errors strengthen
the estimate to a strict bound on the right derivative. The final comparison uses
only that derivative bound, continuity and explicit forward bounds.
-/

noncomputable section

namespace Bio.ross_macdonald_waning_immunity_global_stability
namespace Stability

set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Set Filter Topology

/-! ## Scalar inequalities for the entropy production on the two ranges of x. -/

def loss (x : ℝ) := 1/x + 2*Real.sqrt x - 3

def rate (x : ℝ) := 1 - 1/x

def gap (h : ℝ) := (1 - Real.sqrt (1-h))^2

lemma loss_sq {x : ℝ} (hx : 0 < x) :
    x * loss x = (1 - Real.sqrt x)^2 * (2 * Real.sqrt x + 1) := by
  unfold loss
  have h := Real.sq_sqrt hx.le
  rw [mul_sub, mul_add, mul_one_div_cancel hx.ne']
  linear_combination ((3:ℝ) - 2*Real.sqrt x) * h

lemma loss_low {x : ℝ} (hx : 0 < x) : (1 - Real.sqrt x)^2 ≤ x * loss x := by
  rw [loss_sq hx]
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.sqrt_nonneg x])

lemma loss_pos {x : ℝ} (hx : 0 < x) : 0 ≤ loss x :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (loss_low hx)) hx

lemma gap_nonneg (h : ℝ) : 0 ≤ gap h := sq_nonneg _

lemma gap_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : gap h ≤ h^2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-h by linarith)
  have hp := Real.sqrt_nonneg (1-h)
  have hp1 : Real.sqrt (1-h) ≤ 1 := by nlinarith
  unfold gap
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2

lemma gap_half {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1/2) : gap h ≤ h^2/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-h by linarith)
  have hp := Real.sqrt_nonneg (1-h)
  have hh : 2 ≤ (1 + Real.sqrt (1-h))^2 := by nlinarith
  have he : gap h * (1 + Real.sqrt (1-h))^2 = h^2 := by
    unfold gap
    rw [← mul_pow]
    congr 1
    nlinarith
  linarith only [he, mul_le_mul_of_nonneg_left hh (gap_nonneg h)]

lemma rate_low {x : ℝ} (hx : 1 ≤ x) :
    rate x + 3*(rate x)^2/4 ≤ 2*(Real.sqrt x-1) := by
  have hx' : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  let s := Real.sqrt x
  have he : s^2 = x := Real.sq_sqrt hx'.le
  have hp : 0 < s := by dsimp [s]; linarith
  change rate x + 3*(rate x)^2/4 ≤ 2*(s-1)
  unfold rate
  rw [← he]
  field_simp
  linarith only [show 0 ≤ (s-1)^3*(8*s^2+9*s+3) by
    have : 0 ≤ s-1 := by dsimp [s]; linarith
    positivity]

lemma rate_high {x : ℝ} (hx : 1 ≤ x) (hr : 1/2 ≤ rate x) :
    rate x + (rate x)^2 ≤ 2*(Real.sqrt x-1) := by
  have hx' : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  let s := Real.sqrt x
  have he : s^2 = x := Real.sq_sqrt hx'.le
  have hp : 0 < s := by dsimp [s]; linarith
  change rate x + (rate x)^2 ≤ 2*(s-1)
  unfold rate at hr ⊢
  field_simp at hr
  have hf : 0 ≤ 2*s*(s^2-1)-1 := by
    have hs' : 1 ≤ s := hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ s^2-1 by linarith)]
  rw [← he]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (s-1)) hf]

lemma neg_small {x u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ (1-u)/u * loss x + 2*(Real.sqrt x-1) + min ((1+u)*(1-x)) (u*(1+u)) := by
  have hs := Real.sq_sqrt hx.le
  have hl : (1 - Real.sqrt x)^2 ≤ loss x :=
    (loss_low hx).trans (mul_le_of_le_one_left (loss_pos hx) hx1)
  have hr : (1 - Real.sqrt x)^2 ≤ 1-x := by
    have hs1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
    nlinarith [Real.sqrt_nonneg x]
  rcases le_total (1-x) u with h | h
  · rw [mul_comm u (1+u), min_eq_left (mul_le_mul_of_nonneg_left h (by positivity))]
    have hu2 : 1-u ≤ (1-u)/u :=
      (le_div_iff₀ hu).mpr (by nlinarith)
    linarith only [hs, mul_le_mul_of_nonneg_right hu2 (loss_pos hx),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu1), mul_le_mul_of_nonneg_left hr hu.le]
  · rw [mul_comm u (1+u), min_eq_right (mul_le_mul_of_nonneg_left h (by positivity))]
    have hi := (loss_low hx).trans (mul_le_mul_of_nonneg_right
      (show x ≤ 1-u by linarith) (loss_pos hx))
    field_simp
    linarith only [hi, sq_nonneg (1-Real.sqrt x-u), show 0 ≤ u^3 by positivity]

lemma neg_small_aux {x u h α γ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hu : 0 < u)
    (hu1 : u ≤ 1) (hh : 0 ≤ h) (ha : 0 ≤ α) (hg : 0 < γ) (hs : h+α+γ = 1) :
    0 ≤ (1-u)/u * loss x + 2*(Real.sqrt x-1) +
      (1+h)*(h*u + (1+u)*(γ*(1-x)+α*u)) + h^2 - gap h := by
  let w := min ((1+u)*(1-x)) (u*(1+u))
  have hw : w ≤ u*(1+u) := min_le_right _ _
  have hw' : w ≤ (1+u)*(1-x) := min_le_left _ _
  have h1 : h ≤ 1 := by linarith
  have hm : w ≤ (1+h)*(h*u + (1+u)*(γ*(1-x)+α*u)) := by
    have hw2 : w ≤ 2*u := by nlinarith
    have he : w ≤ (1+h)*h*u + (1+h)*(1-h)*w := by
      linarith only [mul_le_mul_of_nonneg_left hw2 (sq_nonneg h),
        mul_nonneg (mul_nonneg hh (sub_nonneg.mpr h1)) hu.le]
    calc
      w ≤ _ := he
      _ = (1+h)*h*u + (1+h)*(γ*w + α*w) := by rw [show 1-h = γ+α by linarith]; ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ (1+h)*γ by positivity),
          mul_le_mul_of_nonneg_left hw (show 0 ≤ (1+h)*α by positivity)]
  have hn : 0 ≤ (1-u)/u * loss x + 2*(Real.sqrt x-1) + w := neg_small hx hx1 hu hu1
  linarith only [hn, hm, gap_le hh h1]

lemma neg_big_bound {x h T : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hl : T ≤ rate x + rate x ^ 2)
    (hm : T ≤ rate x + rate x*h - h^2 + gap h)
    (ht : rate x ≤ h → T ≤ (1-h^2)*(x-1)) : T ≤ 2*(Real.sqrt x-1) := by
  have hx' : 0 < x := by linarith
  rcases le_total (1/2) (rate x) with hr | hr
  · exact hl.trans (rate_high hx hr)
  rcases le_total h (1/2) with hh2 | hh2
  · linarith only [sq_nonneg (rate x - h), sq_nonneg (rate x), gap_half hh hh2, hm, rate_low hx]
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  specialize ht (hr.trans hh2)
  unfold rate at hr
  field_simp at hr
  have hs' := Real.sq_sqrt hx'.le
  have hh3 : 1-h^2 ≤ 3/4 := by nlinarith
  have he : Real.sqrt x ≤ 3/2 := by nlinarith
  linarith only [hs', ht, mul_le_mul_of_nonneg_right hh3 (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs), hs]

lemma neg_big_aux {x u h α γ : ℝ} (hx : 1 ≤ x) (hu : 0 < u)
    (hh : 0 ≤ h) (ha : 0 ≤ α) (hg : 0 < γ) (hs : h+α+γ = 1) (hγ : γ*x ≤ 1) :
    0 ≤ (1+h)*(h*u + (1+u)*(γ*(1-x)+α*u)) + h^2 - gap h + 2*(Real.sqrt x-1) := by
  let T := -(1+h)*(h*u + (1+u)*(γ*(1-x)+α*u)) - h^2 + gap h
  have hh1 : h ≤ 1 := by linarith
  have hx' : 0 < x := by linarith
  have hgp : gap h ≤ h^2 := gap_le hh hh1
  have hu' : 0 ≤ 1+h := by linarith
  have hp0 : 0 ≤ rate x := by unfold rate; field_simp; linarith
  have hp1 : 1 - rate x = 1/x := by unfold rate; ring
  have hpx : (1-rate x)*(x-1) = rate x := by rw [hp1]; unfold rate; field_simp
  have hha : rate x ≤ h+α := by
    unfold rate
    have hg' : γ ≤ 1/x := (le_div_iff₀ hx').mpr hγ
    linarith
  have hbase : T ≤ (1+h)*rate x-h^2+gap h := by
    have hQ : -(h*u + (1+u)*(γ*(1-x)+α*u)) ≤ rate x := by
      have hr : γ*(x-1) ≤ rate x := by
        rw [← hpx]
        exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hx)
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+u by positivity),
        mul_le_mul_of_nonneg_right hha hu.le, mul_nonneg ha (sq_nonneg u)]
    unfold T
    linarith only [mul_le_mul_of_nonneg_left hQ hu']
  have hT : rate x ≤ h → T ≤ (1-h^2)*(x-1) := by
    intro hph
    have hq : (1-h)*(x-1) ≤ rate x := by
      calc
        _ ≤ (1-rate x)*(x-1) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hx)
        _ = _ := hpx
    have hhg : γ ≤ 1-h := by linarith
    have hQ : -(h*u + (1+u)*(γ*(1-x)+α*u)) ≤ (1-h)*(x-1) := by
      linarith only [mul_le_mul_of_nonneg_right hhg
        (show 0 ≤ (x-1)*(1+u) from mul_nonneg (sub_nonneg.mpr hx) (by positivity)),
        mul_le_mul_of_nonneg_right (hq.trans hph) hu.le,
        mul_nonneg ha (show 0 ≤ u*(1+u) by positivity)]
    unfold T
    linarith only [mul_le_mul_of_nonneg_left hQ hu', hgp]
  have hl : T ≤ rate x + rate x ^ 2 := by
    rcases le_total h (rate x) with hp | hp
    · linarith only [hbase, hgp, mul_le_mul_of_nonneg_right hp hp0]
    · have he : (1-h^2)*(x-1) ≤ (1-(rate x)^2)*(x-1) := by
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hx)
      linarith only [hT hp, he, congrArg (fun z ↦ (1+rate x)*z) hpx]
  have hv := neg_big_bound hx hh hh1 hl
    (show T ≤ rate x + rate x*h - h^2 + gap h by linarith only [hbase]) hT
  unfold T at hv
  linarith only [hv]

/-! ## The two-memory correction. The negative branch uses both x ≤ H and v ≥ -1. -/

def den (A d : ℝ) := 1+A+d

def frac (A d : ℝ) := max d 0 / den A d

def shift (A d : ℝ) := d + den A d * gap (frac A d)

def U (v : ℝ) := v^2/2-v^3/3

def F (A v d : ℝ) :=
  if 0 ≤ v then v^2/(2*den A d) else (1+frac A d)*U v/den A d

def fv (A v d : ℝ) :=
  if 0 ≤ v then v/den A d else (1+frac A d)*(v-v^2)/den A d

def fd (A v d : ℝ) (right : Bool) :=
  if 0 ≤ v then -v^2/(2*(den A d)^2)
  else if right then -2*frac A d*U v/(den A d)^2 else -U v/(den A d)^2

def remn (A x v d : ℝ) :=
  loss x - v*rate x + fv A v d * (x-1+A*v-d) + shift A d / den A d * v

lemma frac_pos {A d : ℝ} (hH : 0 < den A d) : 0 ≤ frac A d :=
  div_nonneg (le_max_right _ _) hH.le

lemma frac_lt {A d : ℝ} (hA : 0 ≤ A) (hH : 0 < den A d) : frac A d < 1 := by
  unfold frac
  rw [div_lt_one hH]
  exact max_lt (by unfold den; linarith) hH

lemma frac_neg {A d : ℝ} (hd : d ≤ 0) : frac A d = 0 := by
  simp [frac, max_eq_right hd]

lemma shift_neg {A d : ℝ} (hd : d ≤ 0) : shift A d = d := by
  simp [shift, frac_neg hd, gap]

lemma shift_ge {A d : ℝ} (hH : 0 < den A d) : d ≤ shift A d :=
  le_add_of_nonneg_right (mul_nonneg hH.le (gap_nonneg _))

lemma shift_mul {A d : ℝ} (hH : 0 < den A d) : 0 ≤ shift A d * d := by
  rcases le_total d 0 with h|h
  · rw [shift_neg h]; exact mul_self_nonneg _
  exact mul_nonneg (h.trans (shift_ge hH)) h

lemma neg_base {A x d u : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hd : 0 ≤ d)
    (hh : x ≤ den A d) (hu : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ loss x + u*rate x + ((1+frac A d)*(-u-u^2)/den A d) * (x-1-A*u-d) -
      shift A d / den A d * u := by
  have hH := hx.trans_le hh
  have hg : 0 < 1 / den A d := by positivity
  have ha : 0 ≤ A / den A d := by positivity
  have hq := frac_pos hH
  have hs : frac A d + A/den A d + 1/den A d = 1 := by
    rw [frac, max_eq_left hd, ← add_div, ← add_div]
    exact (div_eq_iff hH.ne').mpr (by unfold den; ring)
  let B := (1+frac A d)*(frac A d*u+(1+u)*((1/den A d)*(1-x)+A/den A d*u))
  have he : 0 ≤ (1-u)/u * loss x + 2*(Real.sqrt x-1) + B +
      (frac A d)^2 - gap (frac A d) := by
    rcases le_total x 1 with hx1|hx1
    · exact neg_small_aux hx hx1 hu hu1 hq ha hg hs
    · have hγ : (1/den A d)*x ≤ 1 := by field_simp; exact hh
      have hb := neg_big_aux hx1 hu hq ha hg hs hγ
      have hl := mul_nonneg (div_nonneg (sub_nonneg.mpr hu1) hu.le) (loss_pos hx)
      unfold B
      linarith only [hb, hl]
  have hid : loss x + u*rate x + ((1+frac A d)*(-u-u^2)/den A d) * (x-1-A*u-d) -
      shift A d / den A d * u =
      u*((1-u)/u * loss x + 2*(Real.sqrt x-1) + B + (frac A d)^2 - gap (frac A d)) := by
    unfold B loss rate shift
    rw [show frac A d = d/den A d by simp [frac, max_eq_left hd]]
    field_simp
    unfold den
    ring
  rw [hid]
  exact mul_nonneg hu.le he

lemma neg_side {A x d u : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hd : d ≤ 0)
    (hh : x ≤ den A d) (hu : 0 < u) (hu1 : u ≤ 1) : 0 ≤ remn A x (-u) d := by
  have hH := hx.trans_le hh
  let H := den A d
  let Q (s : ℝ) := s*(loss x+u*rate x) + u*(1+u)*(s-x) - (s-1)*u
  have he : den A d * remn A x (-u) d = Q H + A*u^3 := by
    unfold remn fv
    rw [if_neg (by linarith : ¬0 ≤ -u), shift_neg hd, frac_neg hd]
    unfold Q H
    field_simp
    unfold den
    ring
  have hboundary (a : ℝ) (ha : 0 ≤ a) (he' : x ≤ 1+a) : 0 ≤ Q (1+a) + a*u^3 := by
    have hn := neg_base ha hx (le_refl (0:ℝ))
      (show x ≤ den a 0 by unfold den; linarith) hu hu1
    rw [frac_neg (le_refl (0:ℝ)), shift_neg (le_refl (0:ℝ))] at hn
    have hp : 0 < den a 0 := by unfold den; linarith
    field_simp at hn
    unfold den at hn
    unfold Q
    linarith only [hn]
  apply nonneg_of_mul_nonneg_right _ hH
  rw [he]
  have hu3 : 0 ≤ u^3 := by positivity
  change x ≤ H at hh
  rcases le_total 1 H with ho|ho
  · have hn := hboundary (H-1) (by linarith) (by linarith)
    rw [show 1+(H-1)=H by ring] at hn
    have ha : H-1 ≤ A := by unfold H den; linarith
    linarith only [hn, mul_le_mul_of_nonneg_right ha hu3]
  have hq1 : 0 ≤ Q 1 := by simpa using hboundary 0 (by norm_num) (by linarith)
  have hqx : 0 ≤ Q x := by
    have he' : Q x = x*loss x := by unfold Q rate; field_simp; ring
    exact he'.symm ▸ mul_nonneg hx.le (loss_pos hx)
  have hq : 0 ≤ Q H := by
    rcases eq_or_lt_of_le (hh.trans ho) with hx1|hx1
    · rwa [show H = 1 by linarith]
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hx1)
    have h1 := mul_nonneg (sub_nonneg.mpr ho) hqx
    have h2 := mul_nonneg (sub_nonneg.mpr hh) hq1
    unfold Q at *
    linarith only [h1,h2]
  exact add_nonneg hq (mul_nonneg hA hu3)

lemma neg_rem {A x d v : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hv : v < 0)
    (hvl : -1 ≤ v) (hh : x ≤ den A d) : 0 ≤ remn A x v d := by
  let u := -v
  have he : v = -u := by unfold u; ring
  have hu : 0 < u := by unfold u; linarith
  have hu1 : u ≤ 1 := by unfold u; linarith
  rw [he]
  rcases le_total d 0 with hd|hd
  · exact neg_side hA hx hd hh hu hu1
  have hn := neg_base hA hx hd hh hu hu1
  unfold remn fv
  rw [if_neg (show ¬ 0 ≤ -u by linarith), neg_sq]
  linarith only [hn]

lemma pos_aux {x α j : ℝ} (hx : 1 ≤ x) (ha : 0 < α) (hj : 0 < j) (ha1 : α ≤ j^2) :
    -2*Real.sqrt α * (1-1/x) ≤ (j*x-1/x)^2 - α*(x^2-1) := by
  have hp : 0 < x := by linarith
  have hr := Real.sqrt_pos.mpr ha
  have hr1 : Real.sqrt α ≤ j := by
    simpa [Real.sqrt_sq hj.le] using Real.sqrt_le_sqrt ha1
  have h1 := div_le_div_of_nonneg_left (sq_nonneg (j*x-1/x)) hr hr1
  have h2 := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ x^2-1 by nlinarith)
  have h3 : 2/x-2 ≤ (j*x-1/x)^2/j - j*(x^2-1) := by
    field_simp
    linarith only [sq_nonneg (j*x-1)]
  have h4 : 2/x-2 ≤ (j*x-1/x)^2/Real.sqrt α - Real.sqrt α*(x^2-1) := by
    linarith only [h1,h2,h3]
  rw [le_sub_iff_add_le, le_div_iff₀ hr] at h4
  linear_combination h4 - (x^2-1) * Real.sq_sqrt ha.le

lemma pos_coeff {A x d : ℝ} (hA : 0 < A) (hx : 1 ≤ x) (hh : x ≤ den A d) :
    -2*Real.sqrt (A/den A d) * (1-1/Real.sqrt x) ≤
      (x-1)/den A d - rate x + gap (frac A d) := by
  have hx' : 0 < x := by linarith
  have hH := hx'.trans_le hh
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hs' := Real.sqrt_pos.mpr hx'
  have ha : 0 < A/den A d := by positivity
  rcases le_total d 0 with hd|hd
  · let P := 1-1/den A d
    have hp : 0 ≤ P := by unfold P; field_simp; linarith
    have hp1 : P ≤ 1 := by unfold P; field_simp; linarith
    have hp2 : P ≤ A/den A d := by unfold P; field_simp; unfold den; linarith
    have hpa : P ≤ Real.sqrt (A/den A d) := by
      rw [Real.le_sqrt hp ha.le]
      nlinarith
    have he : rate x ≤ 2*(1-1/Real.sqrt x) := by
      unfold rate
      generalize hr : Real.sqrt x = s at hs' ⊢
      have hsq : s^2=x := hr ▸ Real.sq_sqrt hx'.le
      rw [← hsq]
      field_simp
      nlinarith [sq_nonneg (s-1)]
    have hc : -P * rate x ≤ (x-1)/den A d - rate x := by
      unfold P rate
      field_simp
      nlinarith [sq_nonneg (x-1)]
    have hl : 0 ≤ 1-1/Real.sqrt x := by field_simp; linarith
    linarith only [mul_le_mul_of_nonneg_left he hp, mul_le_mul_of_nonneg_right hpa hl,
      hc, gap_nonneg (frac A d)]
  let j := Real.sqrt (1-frac A d)
  have hjs : 0 < 1-frac A d := sub_pos.mpr (frac_lt hA.le hH)
  have hj : 0 < j := Real.sqrt_pos.mpr hjs
  have he : j^2 = 1-d/den A d := by
    unfold j
    rw [Real.sq_sqrt hjs.le, frac, max_eq_left hd]
  have ha1 : A/den A d ≤ j^2 := by rw [he]; field_simp; unfold den; linarith
  have hl := pos_aux hs ha hj ha1
  have hi : (j*Real.sqrt x-1/Real.sqrt x)^2 - A/den A d*((Real.sqrt x)^2-1) =
      (x-1)/den A d-rate x + gap (frac A d) := by
    change _ = _ + (1-j)^2
    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hx'.le,
      show 2*(j*Real.sqrt x)*(1/Real.sqrt x) = 2*j by field_simp]
    rw [sub_sq, he]
    unfold rate
    field_simp
    unfold den
    ring
  exact hl.trans_eq hi

lemma pos_rem {A x d v : ℝ} (hA : 0 < A) (hx : 0 < x) (hv : 0 ≤ v)
    (hh : x ≤ den A d) : A*v^2/(2*den A d) ≤ remn A x v d := by
  have hH := hx.trans_le hh
  let K := (x-1)/den A d - rate x + gap (frac A d)
  have he : remn A x v d = loss x + v*K + A*v^2/den A d := by
    unfold remn K fv shift
    rw [if_pos hv]
    field_simp
    ring
  rw [he, show A*v^2/(2*den A d) = A*v^2/den A d/2 by ring]
  rcases le_total x 1 with hx1|hx1
  · have hK : 0 ≤ K := by
      have hr : 0 ≤ (x-1)/den A d - rate x := by
        unfold rate
        field_simp
        linarith only [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hh)]
      exact add_nonneg hr (gap_nonneg _)
    have hq : 0 ≤ A*v^2/den A d := by positivity
    linarith only [hq, mul_nonneg hv hK, loss_pos hx]
  let y := 1-1/Real.sqrt x
  have hb : -2*Real.sqrt (A/den A d) * y ≤ K := pos_coeff hA hx1 hh
  have hl : 2*y^2 ≤ loss x := by
    unfold y
    have hr := Real.sqrt_pos.mpr hx
    have he' : loss x = (1-1/Real.sqrt x)^2*(2*Real.sqrt x+1) := by
      apply (mul_right_inj' hx.ne').mp
      rw [loss_sq hx]
      conv_rhs => lhs; rw [← Real.sq_sqrt hx.le]
      field_simp
      ring
    rw [he']
    have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
    linarith only [mul_nonneg (sq_nonneg (1-1/Real.sqrt x))
      (show 0 ≤ 2*Real.sqrt x+1-2 by linarith)]
  have hs : Real.sqrt (A/den A d)^2 = A/den A d := Real.sq_sqrt (by positivity)
  have hg := sq_nonneg (Real.sqrt (A/den A d)*v-2*y)
  rw [sub_sq, mul_pow, hs, div_mul_eq_mul_div] at hg
  linarith only [hg, hl, mul_le_mul_of_nonneg_left hb hv]

/-! ## Remaining derivative terms. The case B = 0 leaves an exponentially decaying defect. -/

structure Coefs (k A B C : ℝ) : Prop where
  hC : 0 < C
  hCk : C < k
  hkA : k < A
  hB : 0 ≤ B
  hprod : C*B ≤ (k-C)*(A-k)

lemma Coefs.hk {k A B C : ℝ} (c : Coefs k A B C) : 0 < k :=
  c.hC.trans c.hCk

lemma Coefs.hA {k A B C : ℝ} (c : Coefs k A B C) : 0 < A :=
  c.hk.trans c.hkA

def gd (A B C d : ℝ) := shift A d / (C*B*den A d)

def residual (A B C x v d : ℝ) (r : Bool) :=
  loss x - v*rate x + fv A v d * (x-1+A*v-d) +
    C*(fd A v d r + gd A B C d)*(d+B*v)

def defect (B d : ℝ) := if B = 0 then |d| else 0

lemma defect_nonneg (B d : ℝ) : 0 ≤ defect B d := by unfold defect; split <;> simp [abs_nonneg]

lemma basic_rem {k A B C x v d : ℝ} (c : Coefs k A B C) (hx : 0 < x)
    (hvl : -1 ≤ v) (hh : x ≤ den A d) : 0 ≤ remn A x v d := by
  have hH := hx.trans_le hh
  rcases le_or_gt 0 v with h|h
  · exact (div_nonneg (mul_nonneg c.hA.le (sq_nonneg v))
      (by positivity)).trans (pos_rem c.hA hx h hh)
  · exact neg_rem c.hA.le hx h hvl hh

lemma residual_pos {k A B C x v d : ℝ} {r : Bool} (c : Coefs k A B C)
    (hB : 0 < B) (hx : 0 < x) (hvl : -1 ≤ v) (hh : x ≤ den A d)
    (hvH : (A-k)*v ≤ den A d)
    (hr : (r = true → 0 ≤ d) ∧ (r = false → d ≤ 0)) :
    0 ≤ residual A B C x v d r := by
  have hH := hx.trans_le hh
  have hc := c.hC
  have hp : 0 ≤ shift A d*d/(B*den A d) :=
    div_nonneg (shift_mul hH) (by positivity)
  have he : residual A B C x v d r = remn A x v d +
      C*fd A v d r*(d+B*v) + shift A d*d/(B*den A d) := by
    unfold residual remn gd
    field_simp
    ring
  rw [he]
  rcases le_or_gt 0 v with hv|hv
  · have hdk : C*(d+B*v) ≤ k*den A d := by
      have hd : d ≤ den A d := by unfold den; linarith [c.hA]
      linarith only [mul_le_mul_of_nonneg_left hd hc.le,
        mul_le_mul_of_nonneg_right c.hprod hv,
        mul_le_mul_of_nonneg_left hvH (sub_nonneg.mpr c.hCk.le)]
    have hfd : -(A*v^2/(2*den A d)) ≤ C*fd A v d r*(d+B*v) := by
      rw [fd, if_pos hv]
      have hcA := hdk.trans (mul_le_mul_of_nonneg_right c.hkA.le hH.le)
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hcA (sq_nonneg v)]
    linarith only [pos_rem c.hA hx hv hh, hfd, hp]
  have hrm := neg_rem c.hA.le hx hv hvl hh
  have hU : 0 ≤ U v := by
    unfold U
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hv.le (sq_nonneg v)]
  have hUle : U v ≤ 5*v^2/6 := by
    unfold U
    linarith only [mul_le_mul_of_nonneg_right hvl (sq_nonneg v)]
  have hf : fd A v d r ≤ 0 := by
    rw [fd, if_neg hv.not_ge]
    have hf := frac_pos hH
    split
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by norm_num) hf) hU) (sq_nonneg _)
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rcases le_or_gt (d+B*v) 0 with hb|hb
  · exact add_nonneg (add_nonneg hrm (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hc.le hf) hb)) hp
  have hd : 0 < d := by nlinarith
  have hrt : r = true := by cases r <;> simp_all; linarith
  have hfr : frac A d = d/den A d := by simp [frac, max_eq_left hd.le]
  have h0 := frac_pos hH
  have h1 := frac_lt c.hA.le hH
  have hJ : -frac A d*v ≤ shift A d*d/(B*den A d) := by
    rw [hfr]
    field_simp
    linarith only [hb, shift_ge hH]
  have hf1 : C/den A d * frac A d ≤ 1/4 := by
    have hk : C/den A d ≤ 1-frac A d := by
      rw [hfr]
      field_simp
      unfold den
      linarith [c.hCk, c.hkA]
    linarith only [mul_le_mul_of_nonneg_right hk h0, sq_nonneg (frac A d-1/2)]
  have hf2 : 2*U v ≤ -4*v := by nlinarith
  have hf3 : 2*(C/den A d*frac A d)*U v ≤ -v := by
    linarith only [mul_le_mul_of_nonneg_right hf1 hU, hf2]
  have hfd : frac A d*v ≤ C*fd A v d r*(d+B*v) := by
    rw [fd, if_neg hv.not_ge, if_pos hrt]
    have hh1 : (d+B*v)/den A d ≤ frac A d := by
      rw [hfr]
      exact div_le_div_of_nonneg_right (by nlinarith) hH.le
    have hi := mul_le_mul_of_nonneg_left hh1
      (show 0 ≤ 2*(C/den A d*frac A d)*U v by positivity)
    have hj := mul_le_mul_of_nonneg_right hf3 h0
    calc
      _ ≤ -(2*(C/den A d*frac A d)*U v * ((d+B*v)/den A d)) := by linarith only [hi,hj]
      _ = _ := by ring
  linarith only [hrm, hfd, hJ]

lemma residual_zero {k A C x v d Y : ℝ} {r : Bool} (c : Coefs k A 0 C)
    (hx : 0 < x) (hvl : -1 ≤ v) (hh : x ≤ den A d) (hv : |v| ≤ Y)
    (hd : |d| ≤ 1/2) :
    -(4*Y+8*C*Y^2)*|d| ≤ residual A 0 C x v d r := by
  have hr := basic_rem c hx hvl hh
  have hc := c.hC
  have hy := (abs_nonneg v).trans hv
  have hH := hx.trans_le hh
  have hH2 : 1/2 ≤ den A d := by
    unfold den
    linarith [c.hA, (abs_le.mp hd).1]
  have hf := frac_pos hH
  have hf1 := frac_lt c.hA.le hH
  have hs : |shift A d| ≤ 2*|d| := by
    rcases le_total d 0 with h|h
    · rw [shift_neg h]; linarith [abs_nonneg d]
    rw [abs_of_nonneg (h.trans (shift_ge hH)), abs_of_nonneg h]
    have hfr : frac A d ≤ 1 := hf1.le
    have hg : gap (frac A d) ≤ frac A d :=
      (gap_le hf hfr).trans (by nlinarith)
    have he : den A d * frac A d = d := by
      rw [frac, max_eq_left h]; field_simp
    unfold shift
    linarith only [mul_le_mul_of_nonneg_left hg hH.le, he]
  have hv2 : v^2 ≤ Y^2 := by nlinarith [sq_abs v, (abs_nonneg v)]
  have hd2 : 1/4 ≤ (den A d)^2 := by nlinarith
  have hu : v < 0 → |U v| ≤ Y^2 := by
    intro hvn
    rw [abs_le]
    unfold U
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hvl (sq_nonneg v),
      mul_nonpos_of_nonpos_of_nonneg hvn.le (sq_nonneg v)]
  have hfd : |fd A v d r| ≤ 8*Y^2 := by
    unfold fd
    split
    · rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (show 0 < 2 * (den A d)^2 by positivity), div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hd2 (sq_nonneg Y), hv2, sq_nonneg Y]
    · rename_i hn
      specialize hu (lt_of_not_ge hn)
      split
      · rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg hf, abs_of_pos (by norm_num : (0:ℝ)<2),
          abs_of_nonneg (sq_nonneg (den A d)), div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right hf1.le (abs_nonneg (U v)), hu,
          mul_le_mul_of_nonneg_left hd2 (sq_nonneg Y)]
      · rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (den A d)), div_le_iff₀ (by positivity)]
        linarith only [hu, mul_le_mul_of_nonneg_left hd2 (sq_nonneg Y), sq_nonneg Y]
  have he : residual A 0 C x v d r = remn A x v d +
      C*fd A v d r*d - shift A d/den A d*v := by
    simp [residual, remn, gd]
    ring
  have h1 : |C*fd A v d r*d| ≤ 8*C*Y^2*|d| := by
    rw [abs_mul, abs_mul, abs_of_pos hc]
    linarith only [mul_le_mul_of_nonneg_left hfd
      (show 0 ≤ C*|d| by positivity)]
  have h2 : |shift A d/den A d*v| ≤ 4*Y*|d| := by
    rw [abs_mul, abs_div, abs_of_pos hH]
    have h1' : |shift A d|/den A d ≤ 4*|d| := by
      rw [div_le_iff₀ hH]
      linarith only [hs, mul_le_mul_of_nonneg_left hH2 (abs_nonneg d)]
    linarith only [mul_le_mul h1' hv (abs_nonneg v) (show 0 ≤ 4*|d| by positivity)]
  rw [he]
  linarith only [hr, (abs_le.mp h1).1, (abs_le.mp h2).2]

lemma residual_bound {k A B C x v d Y : ℝ} {r : Bool} (c : Coefs k A B C)
    (hx : 0 < x) (hvl : -1 ≤ v) (hh : x ≤ den A d)
    (hvH : (A-k)*v ≤ den A d) (hv : |v| ≤ Y) (hd : defect B d ≤ 1/2)
    (hr : (r = true → 0 ≤ d) ∧ (r = false → d ≤ 0)) :
    -(4*Y+8*C*Y^2)*defect B d ≤ residual A B C x v d r := by
  rcases eq_or_lt_of_le c.hB with h|h
  · subst B
    simp only [defect, if_pos rfl] at hd ⊢
    exact residual_zero c hx hvl hh hv hd
  · simp [defect, h.ne']
    exact residual_pos c h hx hvl hh hvH hr

/-! ## Primitive and right derivatives, including the two switching surfaces. -/

def G (A B C d : ℝ) := ∫ s in (0:ℝ)..d, gd A B C s

def φ (x : ℝ) := x-1-Real.log x

lemma phi_pos {x : ℝ} (hx : 0 < x) : 0 ≤ φ x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

lemma phi_deriv {f : ℝ → ℝ} {v t : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f v s t) (hp : 0 < f t) :
    HasDerivWithinAt (fun u ↦ φ (f u)) (rate (f t)*v) s t := by
  convert! (hf.sub_const 1).sub (hf.log hp.ne') using 1
  unfold rate
  ring

lemma gd_cont {k A B C d : ℝ} (c : Coefs k A B C) (hH : 0 < den A d) :
    ContinuousAt (gd A B C) d := by
  rcases eq_or_lt_of_le c.hB with h|h
  · subst B
    rw [show gd A 0 C = fun _ ↦ 0 by funext u; simp [gd]]
    exact continuousAt_const
  have hc := c.hC
  have hQ : ContinuousAt (den A) d := by unfold den; fun_prop
  have hF : ContinuousAt (frac A) d := by
    exact (continuousAt_id.max continuousAt_const).div hQ hH.ne'
  have hS : ContinuousAt (shift A) d := by
    unfold shift gap
    fun_prop
  exact hS.div (continuousAt_const.mul hQ) (by positivity)

lemma g_deriv {k A B C d : ℝ} (c : Coefs k A B C) (hH : 0 < den A d) :
    HasDerivAt (G A B C) (gd A B C d) d := by
  have hd : d ∈ Ioi (-(1+A)) := by
    unfold den at hH
    exact show -(1+A)<d by linarith
  have h0 : (0:ℝ) ∈ Ioi (-(1+A)) := by simp; linarith [c.hA]
  have hcs : ContinuousOn (gd A B C) (Ioi (-(1+A))) := by
    intro t ht
    exact (gd_cont c (show 0 < den A t by
      unfold den; rw [mem_Ioi] at ht; linarith)).continuousWithinAt
  have hu : uIcc 0 d ⊆ Ioi (-(1+A)) :=
    (ordConnected_Ioi).uIcc_subset h0 hd
  exact intervalIntegral.integral_hasDerivAt_right (hcs.mono hu).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcs d hd) (gd_cont c hH)

lemma g_nonneg {k A B C d : ℝ} (c : Coefs k A B C) (hH : 0 < den A d) :
    0 ≤ G A B C d := by
  have hc := c.hC
  have hb := c.hB
  unfold G
  rcases le_total 0 d with h|h
  · apply intervalIntegral.integral_nonneg h
    intro t ht
    have ht0 : 0 < den A t := by unfold den; linarith [ht.1, c.hA]
    exact div_nonneg (ht.1.trans (shift_ge ht0)) (by positivity)
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg h
  intro t ht
  have ht0 : 0 < den A t := by unfold den at *; linarith [ht.1]
  apply neg_nonneg.mpr
  unfold gd
  rw [shift_neg ht.2]
  exact div_nonpos_of_nonpos_of_nonneg ht.2 (by positivity)

lemma f_nonneg {A v d : ℝ} (hH : 0 < den A d) : 0 ≤ F A v d := by
  unfold F
  split
  · positivity
  · rename_i hv
    have hU : 0 ≤ U v := by
      unfold U
      have hv' := lt_of_not_ge hv
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hv'.le (sq_nonneg v)]
    have hf := frac_pos hH
    positivity

lemma max_deriv {f : ℝ → ℝ} {a t : ℝ} (hf : HasDerivWithinAt f a (Ici t) t) :
    ∃ r : Bool, ((r = true → 0 ≤ f t) ∧ (r = false → f t ≤ 0)) ∧
      HasDerivWithinAt (fun u ↦ max (f u) 0) (if r then a else 0) (Ici t) t := by
  rcases lt_trichotomy (f t) 0 with h|h|h
  · refine ⟨false, by simp [h.le], ?_⟩
    apply (hasDerivWithinAt_const t (Ici t) (0:ℝ)).congr_of_eventuallyEq_of_mem _ (by simp)
    filter_upwards [hf.continuousWithinAt.eventually (gt_mem_nhds h)] with u hu
    exact max_eq_right (le_of_lt hu)
  · have hlim : HasDerivWithinAt (fun u ↦ max (f u) 0) (max a 0) (Ici t) t := by
      rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope'
        (show t ∉ Ioi t by simp)] at hf ⊢
      apply (hf.max (tendsto_const_nhds (x := (0:ℝ)))).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 ≤ u-t := sub_nonneg.mpr (le_of_lt (show t < u from hu))
      simp only [slope_def_field,h,max_self,sub_zero]
      simpa using max_div_div_right hu' (f u) 0
    rcases le_total a 0 with ha|ha
    · exact ⟨false, by simp [h], by simpa [max_eq_right ha] using hlim⟩
    · exact ⟨true, by simp [h], by simpa [max_eq_left ha] using hlim⟩
  · refine ⟨true, by simp [h.le], ?_⟩
    apply hf.congr_of_eventuallyEq_of_mem _ (by simp)
    filter_upwards [hf.continuousWithinAt.eventually (lt_mem_nhds h)] with u hu
    exact max_eq_left (le_of_lt hu)

lemma f_formula (A v d : ℝ) :
    F A v d = ((max v 0)^2/2 + (1+frac A d)*U (v-max v 0))/den A d := by
  unfold F U
  split
  · rename_i hv
    rw [max_eq_left hv]
    ring
  · rename_i hv
    rw [max_eq_right (le_of_not_ge hv)]
    ring

lemma f_deriv {v d : ℝ → ℝ} {A w e t : ℝ}
    (hv : HasDerivWithinAt v w (Ici t) t) (hd : HasDerivWithinAt d e (Ici t) t)
    (hH : 0 < den A (d t)) :
    ∃ r : Bool, ((r = true → 0 ≤ d t) ∧ (r = false → d t ≤ 0)) ∧
      HasDerivWithinAt (fun u ↦ F A (v u) (d u))
        (fv A (v t) (d t)*w + fd A (v t) (d t) r*e) (Ici t) t := by
  obtain ⟨r,hr,hdm⟩ := max_deriv hd
  obtain ⟨p,hp,hvm⟩ := max_deriv hv
  refine ⟨r,hr,?_⟩
  have hden : HasDerivWithinAt (fun u ↦ den A (d u)) e (Ici t) t := hd.const_add (1+A)
  have hfr := (hdm.div hden hH.ne').const_add 1
  have hn := hv.sub hvm
  have hU := ((hn.pow 2).div_const 2).sub ((hn.pow 3).div_const 3)
  have hF := (((hvm.pow 2).div_const 2).add (hfr.mul hU)).div hden hH.ne'
  simp only [f_formula]
  convert! hF using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold fv fd U frac
  rcases lt_trichotomy (v t) 0 with ht|ht|ht
  · have hb : p = false := by cases p <;> simp_all; linarith
    rw [if_neg ht.not_ge, if_neg ht.not_ge, max_eq_right ht.le, hb]
    cases r
    · rw [max_eq_right (hr.2 rfl)]
      simp only [Bool.false_eq_true, if_false]
      field_simp
      ring
    · simp only [Bool.false_eq_true, if_false, if_true]
      field_simp
      ring
  · rw [ht]
    simp
  · have hb : p = true := by cases p <;> simp_all; linarith
    rw [if_pos ht.le, if_pos ht.le, max_eq_left ht.le, hb]
    simp
    field_simp
    ring

/-! ## A quantitative lower bound on a bounded positive trajectory. -/

structure Rates where
  k : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  m : ℝ
  n : ℝ
  p : ℝ
  q : ℝ
  g : ℝ
  b : ℝ
  co : Coefs k A B C
  bg : 0 < g
  pg : g < p
  hm : 0 < m
  hn : 0 < n
  hq : 0 < q
  hb : 0 < b
  ck : C * b = k * m

lemma Rates.hp (a : Rates) : 0 < a.p := a.bg.trans a.pg

def Rates.base (a : Rates) (Y : ℝ) :=
  min (a.m / Y) (min a.p (a.p*a.q/(2*a.n)))

def Rates.gain (a : Rates) (Y : ℝ) := a.base Y / (40*Y^2)

def Rates.err (a : Rates) (Y : ℝ) := 4*Y+8*a.C*Y^2

def Rates.diss (a : Rates) (x y z : ℝ) :=
  a.m*(x-1)^2/x + a.p*(x*z/y+y/z-2*Real.sqrt x) +
  (a.p*a.q/(2*a.n))*(y/z)*(z-1)^2

def rad (x y z v η : ℝ) := (x-1)^2 + (y-1)^2 + (z-1)^2 + v^2 + |η|

def Rates.energy (a : Rates) (Y x y z v d η : ℝ) :=
  φ x + a.k * φ y + (a.p/a.n)*φ z + (a.g*a.k/a.b)*(F a.A v d + G a.A a.B a.C d) +
  (a.gain Y/(4*a.b))*v^2 + ((a.p*Y+a.gain Y)/a.n)*|η| +
  (a.g*a.err Y/a.m)*defect a.B d

lemma Rates.base_pos (a : Rates) {Y : ℝ} (hY : 0 < Y) : 0 < a.base Y := by
  have := a.hm
  have := a.hn
  have := a.hp
  have := a.hq
  unfold base
  positivity

lemma Rates.gain_pos (a : Rates) {Y : ℝ} (hY : 0 < Y) : 0 < a.gain Y := by
  exact div_pos (a.base_pos hY) (by positivity)

lemma Rates.err_pos (a : Rates) {Y : ℝ} (hY : 0 < Y) : 0 < a.err Y := by
  have hc := a.co.hC
  unfold err
  positivity

lemma Rates.energy_bound (a : Rates) {Y x y z v d η : ℝ} (hY : 0 < Y)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hH : 0 < den a.A d) :
    φ x + a.k * φ y + (a.p/a.n)*φ z + (a.gain Y/(4*a.b))*v^2 +
      ((a.p*Y+a.gain Y)/a.n)*|η| ≤ a.energy Y x y z v d η := by
  have hk := a.co.hk
  have hb := a.hb
  have hg := a.bg
  have hm := a.hm
  have he := a.err_pos hY
  have hff := add_nonneg (f_nonneg (v:=v) hH) (g_nonneg a.co hH)
  have hh := mul_nonneg (show 0 ≤ a.g*a.k/a.b by positivity) hff
  have hdd := mul_nonneg (show 0 ≤ a.g*a.err Y/a.m by positivity) (defect_nonneg a.B d)
  unfold energy
  linarith only [hh,hdd]

lemma Rates.energy_nn (a : Rates) {Y x y z v d η : ℝ} (hY : 0 < Y)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hH : 0 < den a.A d) :
    0 ≤ a.energy Y x y z v d η := by
  refine le_trans ?_ (a.energy_bound hY hx hy hz hH)
  have hk := a.co.hk
  have hp := a.hp
  have hb := a.hb
  have hn := a.hn
  have hg := a.gain_pos hY
  have x0 := phi_pos hx
  have y0 := phi_pos hy
  have z0 := phi_pos hz
  positivity

lemma diss_aux {Y x y z : ℝ} (hY : 1 ≤ Y) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hyY : y ≤ Y) (hzY : z ≤ Y) :
    (x-1)^2+(y-1)^2+(z-1)^2 ≤
      40*Y^2*((x-1)^2+(x*z/y+y/z-2*Real.sqrt x)+(y/z)*(z-1)^2) := by
  let w := y/z
  let s := Real.sqrt x
  let L := x*z/y+y/z-2*Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hw : 0 < w := div_pos hy hz
  have he : s^2=x := Real.sq_sqrt hx.le
  have hsx : (s-1)^2 ≤ (x-1)^2 := by
    rw [← he]
    linarith only [mul_nonneg (sq_nonneg (s-1))
      (show 0 ≤ s^2 + 2*s by positivity)]
  have hL : (w-s)^2 = w*L := by
    change (y/z-s)^2 = y/z*(x*z/y+y/z-2*s)
    rw [← he]
    field_simp
    ring
  have hL0 : 0 ≤ L := nonneg_of_mul_nonneg_right
    (hL ▸ (sq_nonneg (w-s))) hw
  have hws : (w-1)^2 ≤ 2*(w*L + (x-1)^2) := by
    linarith only [hL, hsx, sq_nonneg (w-2*s+1)]
  have hY2 : 1 ≤ Y^2 := by nlinarith
  have hyz : (y-z)^2 ≤ 2*Y^2*(L+(x-1)^2) := by
    have hz2 : z^2 ≤ Y^2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hws (sq_nonneg z)
    have h2 : y*z ≤ Y^2 := by nlinarith
    have e1 : (w-1)*z = y-z := by unfold w; field_simp
    have e2 : w*z = y := div_mul_cancel₀ _ hz.ne'
    rw [← mul_pow, e1] at h1
    have e3 : w*z^2 = y*z := by rw [sq, ← mul_assoc, e2]
    linarith only [h1, mul_le_mul_of_nonneg_right (e3.trans_le h2) hL0,
      mul_le_mul_of_nonneg_right hz2 (sq_nonneg (x-1))]
  have hz2 : (z-1)^2 ≤ 8*Y^2*((x-1)^2+L) + 2*w*(z-1)^2 := by
    rcases le_total (1/2) w with h|h
    · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (z-1)),
        mul_nonneg (sq_nonneg Y) (add_nonneg (sq_nonneg (x-1)) hL0)]
    · have hh : 1 ≤ 8*((x-1)^2+L) := by
        nlinarith only [h, hws, mul_le_of_le_one_left hL0 (show w ≤ 1 by linarith)]
      have hz1 : (z-1)^2 ≤ Y^2 := by nlinarith
      linarith only [hz1, mul_le_mul_of_nonneg_right hh (sq_nonneg Y),
        mul_nonneg hw.le (sq_nonneg (z-1))]
  have hy2 : (y-1)^2 ≤ 2*((y-z)^2+(z-1)^2) := by nlinarith [sq_nonneg (y-2*z+1)]
  change _ ≤ 40*Y^2*((x-1)^2+L+w*(z-1)^2)
  have hz3 := mul_nonneg hw.le (sq_nonneg (z-1))
  linarith only [hy2, hz2, hyz, mul_nonneg (sq_nonneg Y) hL0,
    mul_le_mul_of_nonneg_right hY2 (sq_nonneg (x-1)),
    mul_le_mul_of_nonneg_right hY2 hz3, sq_nonneg (x-1), hz3]

lemma Rates.diss_bound (a : Rates) {Y x y z : ℝ} (hY : 1 ≤ Y) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hxY : x ≤ Y) (hyY : y ≤ Y) (hzY : z ≤ Y) :
    a.gain Y * ((x-1)^2+(y-1)^2+(z-1)^2) ≤ a.diss x y z := by
  have hp := a.hp
  have hY0 : 0 < Y := by linarith
  have hb := a.base_pos hY0
  have h1 : a.base Y ≤ a.m/x :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left a.hm.le hx hxY)
  have h2 : a.base Y ≤ a.p := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : a.base Y ≤ a.p*a.q/(2*a.n) := (min_le_right _ _).trans (min_le_right _ _)
  have h4 : 0 ≤ x*z/y+y/z-2*Real.sqrt x := by
    have e : x*z/y+y/z-2*Real.sqrt x = (y/z-Real.sqrt x)^2/(y/z) := by
      rw [sub_sq, Real.sq_sqrt hx.le]; field_simp; ring
    rw [e]
    positivity
  have he : a.gain Y * (40*Y^2) = a.base Y := div_mul_cancel₀ _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (diss_aux hY hx hy hz hyY hzY)
    (a.gain_pos hY0).le)
  rw [← mul_assoc, he]
  unfold diss
  have hi := mul_le_mul_of_nonneg_right h1 (sq_nonneg (x-1))
  rw [div_mul_eq_mul_div] at hi
  linarith only [hi, mul_le_mul_of_nonneg_right h2 h4,
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ (y/z)*(z-1)^2 by positivity)]

/-! ## The full corrected energy and its one-sided differential inequality. -/

lemma neg_abs_deriv {f : ℝ → ℝ} {t m : ℝ}
    (hf : HasDerivWithinAt f (-m*f t) (Ici t) t) :
    HasDerivWithinAt (fun u ↦ |f u|) (-m*|f t|) (Ici t) t := by
  obtain ⟨r,hr,hd⟩ := max_deriv hf
  have e : (fun u ↦ |f u|) = (fun u ↦ 2*max (f u) 0) - f := by
    funext u
    simp only [Pi.sub_apply]
    rcases le_total 0 (f u) with h|h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [e]
  convert! (hd.const_mul 2).sub hf using 1
  cases r
  · rw [abs_of_nonpos (hr.2 rfl)]; simp
  · rw [abs_of_nonneg (hr.1 rfl)]; simp; ring

lemma defect_deriv {d v : ℝ → ℝ} {B m t : ℝ}
    (hd : HasDerivWithinAt d (-m*(d t+B*v t)) (Ici t) t) :
    HasDerivWithinAt (fun u ↦ defect B (d u)) (-m*defect B (d t)) (Ici t) t := by
  by_cases h : B=0
  · simp only [defect,if_pos h]
    apply neg_abs_deriv
    simpa [h] using hd
  · simp only [defect,if_neg h,mul_zero]
    exact hasDerivWithinAt_const _ _ _

lemma Rates.eta_bound (a : Rates) {Y y z η : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hY : y ≤ Y) (he : |η| ≤ a.q/(4*a.n)) :
    a.p*η*y*(z-1)/z ≤ (a.p*a.q/(2*a.n))*(y/z)*(z-1)^2 + a.p*Y*|η| := by
  have hp := a.hp
  have hq := a.hq
  have hn := a.hn
  have hY0 := hy.trans_le hY
  have h0 := le_abs_self (a.p*η*y*(z-1)/z)
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hy, abs_of_pos hz] at h0
  apply h0.trans
  rcases le_total z (1/2) with h|h
  · have hl : |η| ≤ a.q/(2*a.n)*(1-z) := by
      have h1 : 0 < a.q/(2*a.n) := by positivity
      have h2 := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-z by linarith) h1.le
      rw [show a.q/(2*a.n)*(1/2) = a.q/(4*a.n) by ring] at h2
      exact he.trans h2
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [abs_of_nonpos (by linarith : z-1 ≤ 0)]
    have hi := mul_le_mul_of_nonneg_left hl (show 0 ≤ a.p*y*(1-z)/z by
      have hh : 0 < 1-z := by linarith
      positivity)
    convert! hi using 1 <;> ring
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [div_le_iff₀ hz]
    have h1 : |z-1| ≤ z := by rw [abs_le]; constructor <;> linarith
    have h2 := mul_le_mul hY h1 (abs_nonneg _) hY0.le
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ a.p*|η| by positivity)]

def Rates.edot (a : Rates) (Y x y z v d η : ℝ) (r : Bool) :=
  rate x * (a.m*(1-x)+a.p*(1-x*z)+a.g*v) +
  a.k * (rate y * (a.p/a.k*(x*z-y))) +
  a.p/a.n * (rate z * (a.n*(y-z)-a.q*y*(z-1)+a.n*η*y)) +
  a.g*a.k/a.b * ((fv a.A v d*(-(a.b/a.k)*(x-1+a.A*v-d)) +
    fd a.A v d r*(-a.m*(d+a.B*v))) + gd a.A a.B a.C d*(-a.m*(d+a.B*v))) +
  a.gain Y/(4*a.b)*(2*v*(a.b*(y-1-v))) +
  (a.p*Y+a.gain Y)/a.n*(-a.n*|η|) +
  a.g*a.err Y/a.m*(-a.m*defect a.B d)

lemma Rates.edot_id (a : Rates) {Y x y z v d η : ℝ} {r : Bool} (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) :
    a.edot Y x y z v d η r =
      -(a.p-a.g)*loss x - a.diss x y z -
      a.g*(residual a.A a.B a.C x v d r + a.err Y * defect a.B d) +
      (a.p*η*y*(z-1)/z - ((a.p*a.q/(2*a.n))*(y/z)*(z-1)^2 + a.p*Y*|η|)) +
      a.gain Y/2*v*(y-1-v) - a.gain Y*|η| := by
  have hm := a.hm
  have hn := a.hn
  have hk := a.co.hk
  have hb := a.hb
  have hck : a.k*a.m/a.b = a.C := (div_eq_iff hb.ne').mpr a.ck.symm
  have he1 : a.g*a.k/a.b * ((fv a.A v d*(-(a.b/a.k)*(x-1+a.A*v-d)) +
      fd a.A v d r*(-a.m*(d+a.B*v))) + gd a.A a.B a.C d*(-a.m*(d+a.B*v))) =
      -a.g*(fv a.A v d*(x-1+a.A*v-d)+
      a.C*(fd a.A v d r+gd a.A a.B a.C d)*(d+a.B*v)) := by
    conv_rhs => arg 2; arg 2; arg 1; arg 1; rw [← hck]
    field_simp
    ring
  unfold edot
  rw [he1]
  unfold diss residual loss rate
  field_simp
  ring

lemma Rates.edot_le (a : Rates) {Y x y z v d η : ℝ} {r : Bool} (hY : 1 ≤ Y)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxY : x ≤ Y) (hyY : y ≤ Y) (hzY : z ≤ Y)
    (hvl : -1 ≤ v) (hv : |v| ≤ Y)
    (hh : x ≤ den a.A d) (hvH : (a.A-a.k)*v ≤ den a.A d)
    (he : |η| ≤ a.q/(4*a.n)) (hd : defect a.B d ≤ 1/2)
    (hr : (r = true → 0 ≤ d) ∧ (r = false → d ≤ 0)) :
    a.edot Y x y z v d η r ≤ -(a.gain Y/4)*rad x y z v η := by
  rw [a.edot_id hx hy hz]
  have hg := (a.gain_pos (hx.trans_le hxY)).le
  have hl := mul_nonneg (sub_nonneg.mpr a.pg.le) (loss_pos hx)
  have hD := a.diss_bound hY hx hy hz hxY hyY hzY
  have hη := a.eta_bound hy hz hyY he
  have hR : 0 ≤ residual a.A a.B a.C x v d r + a.err Y * defect a.B d := by
    have h := residual_bound a.co hx hvl hh hvH hv hd hr
    unfold err
    linarith only [h]
  unfold rad
  linarith only [hl, hD, hη, mul_nonneg a.bg.le hR, mul_nonneg hg (sq_nonneg (y-1-v)),
    mul_nonneg hg (sq_nonneg (x-1)), mul_nonneg hg (sq_nonneg (y-1)),
    mul_nonneg hg (sq_nonneg (z-1)), mul_nonneg hg (abs_nonneg η)]

structure Path (a : Rates) (x y z v d η : ℝ → ℝ) : Prop where
  xpos : ∀ t, 0 ≤ t → 0 < x t
  ypos : ∀ t, 0 ≤ t → 0 < y t
  zpos : ∀ t, 0 ≤ t → 0 < z t
  vlow : ∀ t, 0 ≤ t → -1 ≤ v t
  shiftEq : ∀ t, 0 ≤ t → d t = x t-1+a.k*(y t-1)+(a.A-a.k)*v t
  dx : ∀ t, 0 ≤ t → HasDerivWithinAt x
    (a.m*(1-x t)+a.p*(1-x t*z t)+a.g*v t) (Ici 0) t
  dy : ∀ t, 0 ≤ t → HasDerivWithinAt y (a.p/a.k*(x t*z t-y t)) (Ici 0) t
  dz : ∀ t, 0 ≤ t → HasDerivWithinAt z
    (a.n*(y t-z t)-a.q*y t*(z t-1)+a.n*η t*y t) (Ici 0) t
  dv : ∀ t, 0 ≤ t → HasDerivWithinAt v (a.b*(y t-1-v t)) (Ici 0) t
  dd : ∀ t, 0 ≤ t → HasDerivWithinAt d (-a.m*(d t+a.B*v t)) (Ici 0) t
  de : ∀ t, 0 ≤ t → HasDerivWithinAt η (-a.n*η t) (Ici 0) t

lemma Path.bounds {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) {t : ℝ} (ht : 0 ≤ t) :
    x t ≤ den a.A (d t) ∧ (a.A-a.k)*v t ≤ den a.A (d t) := by
  unfold den
  rw [P.shiftEq t ht]
  have h1 := mul_nonneg (sub_nonneg.mpr a.co.hkA.le)
    (show 0 ≤ 1+v t by linarith [P.vlow t ht])
  constructor <;> linarith [P.xpos t ht, mul_pos a.co.hk (P.ypos t ht), a.co.hkA]

lemma Path.edot {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ r : Bool, ((r = true → 0 ≤ d t) ∧ (r = false → d t ≤ 0)) ∧
      HasDerivWithinAt (fun u ↦ a.energy Y (x u) (y u) (z u) (v u) (d u) (η u))
        (a.edot Y (x t) (y t) (z t) (v t) (d t) (η t) r) (Ici t) t := by
  have hs : Ici t ⊆ Ici 0 := Ici_subset_Ici.mpr ht
  have hx := phi_deriv ((P.dx t ht).mono hs) (P.xpos t ht)
  have hy := (phi_deriv ((P.dy t ht).mono hs) (P.ypos t ht)).const_mul a.k
  have hz := (phi_deriv ((P.dz t ht).mono hs) (P.zpos t ht)).const_mul (a.p/a.n)
  have hv := (P.dv t ht).mono hs
  have hd := (P.dd t ht).mono hs
  have he := neg_abs_deriv ((P.de t ht).mono hs)
  have hH := (P.xpos t ht).trans_le (P.bounds ht).1
  have hv' : HasDerivWithinAt v (-(a.b/a.k)*(x t-1+a.A*v t-d t)) (Ici t) t := by
    convert! hv using 1
    rw [P.shiftEq t ht]
    have := a.co.hk
    field_simp
    ring
  obtain ⟨r,hr,hf⟩ := f_deriv hv' hd hH
  have hg := (g_deriv a.co hH).comp_hasDerivWithinAt t hd
  refine ⟨r,hr,?_⟩
  have h1 := ((hx.add hy).add hz).add ((hf.add hg).const_mul (a.g*a.k/a.b))
  have h2 := h1.add ((hv.pow 2).const_mul (a.gain Y/(4*a.b)))
  have h3 := h2.add (he.const_mul ((a.p*Y+a.gain Y)/a.n))
  have h4 := h3.add ((defect_deriv hd).const_mul (a.g*a.err Y/a.m))
  convert! h4 using 1
  unfold Rates.edot
  norm_num

/-! ## Comparison of the energy with a distance from the normalized equilibrium. -/

abbrev Vec := Fin 5 → ℝ
def pack (x y z v η : ℝ) : Vec := ![x,y,z,v,η]
def center : Vec := pack 1 1 1 0 0
def Rates.offset (a : Rates) (u : Vec) : ℝ := u 0-1+a.k*(u 1-1)+(a.A-a.k)*u 3
def Rates.value (a : Rates) (Y : ℝ) (u : Vec) :=
  a.energy Y (u 0) (u 1) (u 2) (u 3) (a.offset u) (u 4)

lemma rad_nn (x y z v η : ℝ) : 0 ≤ rad x y z v η := by unfold rad; positivity

lemma rad_dist {x y z v η ε : ℝ} (he : 0 < ε)
    (h : rad x y z v η < min (ε^2) ε) : dist (pack x y z v η) center < ε := by
  have h1 := lt_min_iff.mp h
  have hsq (t : ℝ) (ht : t^2 ≤ rad x y z v η) : |t| < ε := by
    simpa [abs_of_pos he] using sq_lt_sq.mp (ht.trans_lt h1.1)
  have ha : |η| ≤ rad x y z v η := le_add_of_nonneg_left (by positivity)
  have hx := hsq (x-1) (by unfold rad; nlinarith [abs_nonneg η, sq_nonneg (y-1), sq_nonneg (z-1), sq_nonneg v])
  have hy := hsq (y-1) (by unfold rad; nlinarith [abs_nonneg η, sq_nonneg (x-1), sq_nonneg (z-1), sq_nonneg v])
  have hz := hsq (z-1) (by unfold rad; nlinarith [abs_nonneg η, sq_nonneg (y-1), sq_nonneg (x-1), sq_nonneg v])
  have hv := hsq v (by unfold rad; nlinarith [abs_nonneg η, sq_nonneg (y-1), sq_nonneg (z-1), sq_nonneg (x-1)])
  have hη := ha.trans_lt h1.2
  rw [dist_pi_lt_iff he]
  intro i
  fin_cases i <;> simp [pack,center,Real.dist_eq,hx,hy,hz,hv,hη]

lemma phi_bound {x Y : ℝ} (hY : 1 ≤ Y) (hx : 0 < x) (hb : x ≤ Y) :
    (x-1)^2 ≤ 4*Y*φ x := by
  have hs := Real.sqrt_pos.mpr hx
  have hl := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at hl
  have h2 := Real.sq_sqrt hx.le
  have hp : (Real.sqrt x-1)^2 ≤ φ x := by
    unfold φ
    nlinarith only [h2, hl]
  have hq : (Real.sqrt x+1)^2 ≤ 4*Y := by nlinarith
  have he : (x-1)^2 = (Real.sqrt x-1)^2*(Real.sqrt x+1)^2 := by
    rw [← mul_pow]
    congr 1
    nlinarith
  rw [he,mul_comm (4*Y)]
  exact mul_le_mul hp hq (sq_nonneg _) (phi_pos hx)

def Rates.weight (a : Rates) (Y : ℝ) :=
  min ((min 1 (min a.k (a.p/a.n)))/(4*Y))
    (min (a.gain Y/(4*a.b)) ((a.p*Y+a.gain Y)/a.n))

lemma Rates.weight_pos (a : Rates) {Y : ℝ} (hy : 0 < Y) : 0 < a.weight Y := by
  have h1 := a.co.hk
  have h2 := a.hn
  have h3 := a.hp
  have h4 := a.hb
  have h5 := a.gain_pos hy
  unfold weight
  positivity

lemma Rates.rad_bound (a : Rates) {Y x y z v d η : ℝ} (hY : 1 ≤ Y)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hH : 0 < den a.A d)
    (hxY : x ≤ Y) (hyY : y ≤ Y) (hzY : z ≤ Y) :
    a.weight Y * rad x y z v η ≤ a.energy Y x y z v d η := by
  have hy0 := hx.trans_le hxY
  have hw := a.weight_pos hy0
  have hw1 : a.weight Y*(4*Y) ≤ min 1 (min a.k (a.p/a.n)) :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hv : a.weight Y ≤ a.gain Y/(4*a.b) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he : a.weight Y ≤ (a.p*Y + a.gain Y)/a.n :=
    (min_le_right _ _).trans (min_le_right _ _)
  have aux (s w : ℝ) (hs : 0 < s) (hsY : s ≤ Y) (hc : a.weight Y*(4*Y) ≤ w) :
      a.weight Y*(s-1)^2 ≤ w*φ s := by
    exact (mul_le_mul_of_nonneg_left (phi_bound hY hs hsY) hw.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (phi_pos hs))
  refine le_trans ?_ (a.energy_bound hy0 hx hy hz hH)
  unfold rad
  linarith only [aux x 1 hx hxY (hw1.trans (min_le_left _ _)),
    aux y a.k hy hyY (hw1.trans ((min_le_right _ _).trans (min_le_left _ _))),
    aux z (a.p/a.n) hz hzY (hw1.trans ((min_le_right _ _).trans (min_le_right _ _))),
    mul_le_mul_of_nonneg_right hv (sq_nonneg v), mul_le_mul_of_nonneg_right he (abs_nonneg η)]

lemma Rates.offset_cont (a : Rates) : Continuous a.offset := by unfold offset; fun_prop

lemma Rates.offset_center (a : Rates) : a.offset center = 0 := by simp [offset,center,pack]

lemma Rates.value_center (a : Rates) (Y : ℝ) : a.value Y center = 0 := by
  rw [value,a.offset_center]
  simp [pack,center,energy,φ,F,G,defect]

lemma Rates.value_cont (a : Rates) (Y : ℝ) (u : Vec)
    (hx : 0 < u 0) (hy : 0 < u 1) (hz : 0 < u 2) (hH : 0 < den a.A (a.offset u)) :
    ContinuousAt (a.value Y) u := by
  have hd := a.offset_cont.continuousAt (x:=u)
  have hg := (g_deriv a.co hH).continuousAt.comp hd
  have hg' : ContinuousAt (fun p ↦ G a.A a.B a.C (a.offset p)) u := hg
  have hden : ContinuousAt (fun p ↦ den a.A (a.offset p)) u := by unfold den; fun_prop
  have hfr : ContinuousAt (fun p ↦ frac a.A (a.offset p)) u :=
    (hd.max continuousAt_const).div hden hH.ne'
  have hf : ContinuousAt (fun p : Vec ↦ F a.A (p 3) (a.offset p)) u := by
    simp only [f_formula]
    apply ContinuousAt.div _ hden hH.ne'
    have hv : ContinuousAt (fun p : Vec ↦ p 3) u := (continuous_apply _).continuousAt
    have hw : ContinuousAt (fun p : Vec ↦ max (p 3) 0) u := hv.max continuousAt_const
    have hU : ContinuousAt (fun p : Vec ↦ U (p 3-max (p 3) 0)) u :=
      (((hv.sub hw).pow 2).div_const 2).sub (((hv.sub hw).pow 3).div_const 3)
    exact ((hw.pow 2).div_const 2).add ((continuousAt_const.add hfr).mul hU)
  have hb : ContinuousAt (fun p ↦ defect a.B (a.offset p)) u := by
    unfold defect
    split <;> fun_prop
  have hx' := hx.ne'
  have hy' := hy.ne'
  have hz' := hz.ne'
  have hx0 : ContinuousAt (fun p : Vec ↦ φ (p 0)) u :=
    ((continuous_apply 0).continuousAt.sub continuousAt_const).sub
      ((continuous_apply 0).continuousAt.log hx')
  have hy0 : ContinuousAt (fun p : Vec ↦ φ (p 1)) u :=
    ((continuous_apply 1).continuousAt.sub continuousAt_const).sub
      ((continuous_apply 1).continuousAt.log hy')
  have hz0 : ContinuousAt (fun p : Vec ↦ φ (p 2)) u :=
    ((continuous_apply 2).continuousAt.sub continuousAt_const).sub
      ((continuous_apply 2).continuousAt.log hz')
  unfold value energy
  have hp := hx0.add ((continuousAt_const (y:=a.k)).mul hy0)
  refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add (ContinuousAt.add
    (hp.add (continuousAt_const.mul hz0)) (continuousAt_const.mul (hf.add hg')))
    (continuousAt_const.mul ?_)) (continuousAt_const.mul ?_)) (continuousAt_const.mul hb)
  · exact (continuous_apply _).continuousAt.pow 2
  · exact (continuous_apply _).continuousAt.abs

lemma Rates.value_at_center (a : Rates) (Y : ℝ) : ContinuousAt (a.value Y) center := by
  apply a.value_cont <;> simp [center,pack,offset,den]
  linarith [a.co.hA]

lemma Rates.value_small (a : Rates) (Y : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : Vec, dist u center < ρ → a.value Y u < ε := by
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp (a.value_at_center Y) ε he
  refine ⟨ρ,hρ,fun u hu ↦ ?_⟩
  specialize h hu
  rw [Real.dist_eq,a.value_center,sub_zero] at h
  exact (le_abs_self _).trans_lt h

lemma Path.val_eq {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    a.value Y (pack (x t) (y t) (z t) (v t) (η t)) =
    a.energy Y (x t) (y t) (z t) (v t) (d t) (η t) := by
  rw [P.shiftEq t ht]
  rfl

lemma Path.energy_cont {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) (Y : ℝ) :
    ContinuousOn (fun t ↦ a.energy Y (x t) (y t) (z t) (v t) (d t) (η t)) (Ici 0) := by
  let u := fun t ↦ pack (x t) (y t) (z t) (v t) (η t)
  have hc : ContinuousOn u (Ici 0) := by
    intro t ht
    rw [continuousWithinAt_pi]
    intro i
    fin_cases i
    · exact (P.dx t ht).continuousWithinAt
    · exact (P.dy t ht).continuousWithinAt
    · exact (P.dz t ht).continuousWithinAt
    · exact (P.dv t ht).continuousWithinAt
    · exact (P.de t ht).continuousWithinAt
  have hv : ContinuousOn (a.value Y ∘ u) (Ici 0) := by
    intro t ht
    have hd : a.offset (u t) = d t := (P.shiftEq t ht).symm
    have hH : 0 < den a.A (a.offset (u t)) := by
      rw [hd]
      exact (P.xpos t ht).trans_le (P.bounds ht).1
    exact (a.value_cont Y (u t) (P.xpos t ht) (P.ypos t ht) (P.zpos t ht) hH).comp_continuousWithinAt (hc t ht)
  exact hv.congr (fun t ht ↦ (P.val_eq Y ht).symm)

/-! ## A direct argument from the right-derivative bound for convergence and stability. -/

lemma slope_upper {f : ℝ → ℝ} {s t c : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : ContinuousOn f (Ici 0))
    (hb : ∀ u, s ≤ u → ∃ w : ℝ, HasDerivWithinAt f w (Ici u) u ∧ w ≤ c) :
    f t ≤ f s + c*(t-s) := by
  choose! w hw hle using hb
  let R := fun u ↦ f s + c*(u-s)
  have hr (u : ℝ) : HasDerivAt R c u := by
    convert! (((hasDerivAt_id' u).sub_const s).const_mul c).const_add (f s) using 1
    ring
  have hcont : ContinuousOn f (Icc s t) := hf.mono (fun _ hu ↦ hs.trans hu.1)
  have hc : ContinuousOn R (Icc s t) := (continuous_iff_continuousAt.mpr
    (fun u ↦ (hr u).continuousAt)).continuousOn
  have ha : f s ≤ R s := by simp [R]
  exact image_le_of_deriv_right_le_deriv_boundary (f' := w) (B' := fun _ ↦ c) hcont
    (fun _ hu ↦ hw _ hu.1) ha hc (fun _ _ ↦ (hr _).hasDerivWithinAt)
    (fun _ hu ↦ hle _ hu.1) (show t ∈ Icc s t from ⟨ht,le_rfl⟩)

lemma linear_upper {f : ℝ → ℝ} {c M : ℝ} (h0 : f 0 ≤ M)
    (hb : ∀ t, 0 ≤ t → ∃ w : ℝ, HasDerivWithinAt f w (Ici 0) t ∧ w ≤ c*(M-f t)) :
    ∀ t, 0 ≤ t → f t ≤ M := by
  let g := fun u ↦ Real.exp (c*u)*(f u-M)
  have hg (u : ℝ) (hu : 0 ≤ u) :
      ∃ w : ℝ, HasDerivWithinAt g w (Ici 0) u ∧ w ≤ 0 := by
    obtain ⟨w,hw,hb'⟩ := hb u hu
    have h1 := ((hasDerivWithinAt_id u (Ici 0)).const_mul c).exp
    refine ⟨_,h1.mul (hw.sub_const M),?_⟩
    simp only [id_eq]
    linarith only [mul_le_mul_of_nonneg_left hb' (Real.exp_pos (c*u)).le]
  have hc : ContinuousOn g (Ici 0) := by
    intro u hu
    obtain ⟨w,hw,_⟩ := hg u hu
    exact hw.continuousWithinAt
  have hh (u : ℝ) (hu : 0 ≤ u) :
      ∃ w : ℝ, HasDerivWithinAt g w (Ici u) u ∧ w ≤ 0 := by
    obtain ⟨w,hw,h⟩ := hg u hu
    exact ⟨w,hw.mono (Ici_subset_Ici.mpr hu),h⟩
  intro t ht
  have h1 := slope_upper le_rfl ht hc hh
  have h2 : g 0 ≤ 0 := by simp [g,h0]
  have h3 : Real.exp (c*t)*(f t-M) ≤ 0 := by change g t ≤ 0; linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h3 (Real.exp_pos (c*t)))

lemma decay_bound {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hC : ContinuousOn f (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (-c*f t) (Ici t) t) :
    (∀ t, 0 ≤ t → f t ≤ f 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → f t ≤ ε := by
  have hle (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) : f t ≤ f s := by
    have hh (u : ℝ) (hu : s ≤ u) :
        ∃ w : ℝ, HasDerivWithinAt f w (Ici u) u ∧ w ≤ 0 :=
      ⟨_,hd u (hs.trans hu),mul_nonpos_of_nonpos_of_nonneg (by linarith) (hn u (hs.trans hu))⟩
    simpa using slope_upper hs ht hC hh
  refine ⟨fun t ht ↦ hle 0 t le_rfl ht,?_⟩
  intro ε he
  suffices ∃ T : ℝ, 0 ≤ T ∧ f T ≤ ε by
    obtain ⟨T,hT,hb⟩ := this
    exact ⟨T,hT,fun t ht ↦ (hle T t hT ht).trans hb⟩
  by_contra! h
  have hh (u : ℝ) (hu : 0 ≤ u) :
      ∃ w : ℝ, HasDerivWithinAt f w (Ici u) u ∧ w ≤ -c*ε :=
    ⟨_,hd u hu,mul_le_mul_of_nonpos_left (h u hu).le (by linarith)⟩
  let T := (f 0+1)/(c*ε)
  have hT : 0 ≤ T := by have := hn 0 le_rfl; unfold T; positivity
  have ht : T*(c*ε) = f 0+1 := div_mul_cancel₀ _ (by positivity)
  linarith only [slope_upper le_rfl hT hC hh, ht, hn T hT]

lemma Path.eta_small {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) :
    (∀ t, 0 ≤ t → |η t| ≤ |η 0|) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → |η t| ≤ ε := by
  apply decay_bound (f:=fun t ↦ |η t|) a.hn
  · exact fun t ht ↦ (P.de t ht).continuousWithinAt.abs
  · exact fun _ _ ↦ abs_nonneg _
  · exact fun t ht ↦ neg_abs_deriv ((P.de t ht).mono (Ici_subset_Ici.mpr ht))

lemma Path.defect_small {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) :
    (∀ t, 0 ≤ t → defect a.B (d t) ≤ defect a.B (d 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → defect a.B (d t) ≤ ε := by
  apply decay_bound (f:=fun t ↦ defect a.B (d t)) a.hm
  · intro t ht
    unfold defect
    split
    · exact (P.dd t ht).continuousWithinAt.abs
    · exact continuousWithinAt_const
  · exact fun _ _ ↦ defect_nonneg _ _
  · exact fun t ht ↦ defect_deriv ((P.dd t ht).mono (Ici_subset_Ici.mpr ht))

def Box (Y : ℝ) (x y z v : ℝ → ℝ) : Prop :=
  1 ≤ Y ∧ ∀ t, 0 ≤ t → x t ≤ Y ∧ y t ≤ Y ∧ z t ≤ Y ∧ |v t| ≤ Y

def Small (a : Rates) (T : ℝ) (d η : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ∀ t, T ≤ t → |η t| ≤ a.q/(4*a.n) ∧ defect a.B (d t) ≤ 1/2

lemma Path.eventually_small {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) : ∃ T : ℝ, Small a T d η := by
  have hp := a.hq
  have hn := a.hn
  obtain ⟨T,hT,h⟩ := P.eta_small.2 (a.q/(4*a.n)) (by positivity)
  obtain ⟨S,hS,h'⟩ := P.defect_small.2 (1/2) (by norm_num)
  exact ⟨max T S,hT.trans (le_max_left _ _),fun t ht ↦
    ⟨h t ((le_max_left _ _).trans ht),h' t ((le_max_right _ _).trans ht)⟩⟩

lemma Path.small_of_init {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) (he : |η 0| ≤ a.q/(4*a.n))
    (hd : |d 0| ≤ 1/2) : Small a 0 d η := by
  have hd' : defect a.B (d 0) ≤ 1/2 := by unfold defect; split <;> linarith
  exact ⟨le_rfl,fun t ht ↦ ⟨(P.eta_small.1 t ht).trans he,(P.defect_small.1 t ht).trans hd'⟩⟩

def energyPath (a : Rates) (Y : ℝ) (x y z v d η : ℝ → ℝ) (t : ℝ) :=
  a.energy Y (x t) (y t) (z t) (v t) (d t) (η t)

lemma Path.deriv_le {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) {T Y : ℝ}
    (hY : Box Y x y z v) (hT : Small a T d η) {t : ℝ} (ht : T ≤ t) :
    ∃ w : ℝ, HasDerivWithinAt (energyPath a Y x y z v d η) w (Ici t) t ∧
      w ≤ -(a.gain Y/4)*rad (x t) (y t) (z t) (v t) (η t) := by
  have ht0 := hT.1.trans ht
  obtain ⟨r,hr,hw⟩ := P.edot Y ht0
  obtain ⟨h1,h2,h3,h4⟩ := hY.2 t ht0
  obtain ⟨h5,h6⟩ := hT.2 t ht
  exact ⟨_, hw, a.edot_le hY.1 (P.xpos t ht0) (P.ypos t ht0) (P.zpos t ht0)
    h1 h2 h3 (P.vlow t ht0) h4 (P.bounds ht0).1 (P.bounds ht0).2 h5 h6 hr⟩

lemma Path.noninc {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) {T Y : ℝ}
    (hY : Box Y x y z v) (hT : Small a T d η) {s t : ℝ} (hs : T ≤ s) (ht : s ≤ t) :
    energyPath a Y x y z v d η t ≤ energyPath a Y x y z v d η s := by
  have hg := a.gain_pos (show 0 < Y by linarith [hY.1])
  have h (u : ℝ) (hu : s ≤ u) :
      ∃ w : ℝ, HasDerivWithinAt (energyPath a Y x y z v d η) w (Ici u) u ∧ w ≤ 0 := by
    obtain ⟨w,hw,hle⟩ := P.deriv_le hY hT (hs.trans hu)
    exact ⟨w,hw,hle.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (rad_nn _ _ _ _ _))⟩
  simpa [energyPath] using slope_upper (hT.1.trans hs) ht (P.energy_cont Y) h

lemma Path.rad_small {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) {T Y : ℝ}
    (hY : Box Y x y z v) (hT : Small a T d η) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, T ≤ t ∧ rad (x t) (y t) (z t) (v t) (η t) < ε := by
  by_contra! h
  let E := energyPath a Y x y z v d η
  have hY0 : 0 < Y := by linarith [hY.1]
  have hg := a.gain_pos hY0
  have hE (u : ℝ) (hu : T ≤ u) : 0 ≤ E u := by
    have h0 := hT.1.trans hu
    exact a.energy_nn hY0 (P.xpos u h0) (P.ypos u h0) (P.zpos u h0)
      ((P.xpos u h0).trans_le (P.bounds h0).1)
  have h1 (u : ℝ) (hu : T ≤ u) :
      ∃ w : ℝ, HasDerivWithinAt E w (Ici u) u ∧ w ≤ -(a.gain Y/4)*ε := by
    obtain ⟨w,hw,hle⟩ := P.deriv_le hY hT hu
    exact ⟨w,hw,hle.trans (mul_le_mul_of_nonpos_left (h u hu) (by linarith))⟩
  let L := (E T+1)/(a.gain Y/4*ε)
  have hp : 0 < L := by have := hE T le_rfl; unfold L; positivity
  have htl : T ≤ T+L := by linarith
  have ht : L*(a.gain Y/4*ε) = E T+1 := div_mul_cancel₀ _ (by positivity)
  have hc : ContinuousOn E (Ici 0) := P.energy_cont Y
  linarith only [slope_upper hT.1 htl hc h1, ht, hE (T+L) htl]

lemma Path.stay {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) {T Y : ℝ}
    (hY : Box Y x y z v) (hT : Small a T d η) {ε : ℝ} (he : 0 < ε)
    {s t : ℝ} (hs : T ≤ s) (ht : s ≤ t)
    (hE : a.value Y (pack (x s) (y s) (z s) (v s) (η s)) < a.weight Y*min (ε^2) ε) :
    dist (pack (x t) (y t) (z t) (v t) (η t)) center < ε := by
  have ht0 := hT.1.trans (hs.trans ht)
  obtain ⟨h1,h2,h3,_⟩ := hY.2 t ht0
  rw [P.val_eq Y (hT.1.trans hs)] at hE
  apply rad_dist he
  apply lt_of_mul_lt_mul_left _ (a.weight_pos (show 0 < Y by linarith [hY.1])).le
  have hr := a.rad_bound (v:=v t) (η:=η t) hY.1 (P.xpos t ht0) (P.ypos t ht0)
    (P.zpos t ht0) ((P.xpos t ht0).trans_le (P.bounds ht0).1) h1 h2 h3
  exact (hr.trans (P.noninc hY hT hs ht)).trans_lt hE

lemma Path.converge {a : Rates} {x y z v d η : ℝ → ℝ}
    (P : Path a x y z v d η) {Y : ℝ} (hY : Box Y x y z v) :
    Tendsto (fun t ↦ pack (x t) (y t) (z t) (v t) (η t)) atTop (𝓝 center) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨T,hT⟩ := P.eventually_small
  have hw := a.weight_pos (show 0 < Y by linarith [hY.1])
  obtain ⟨ρ,hρ,h⟩ := a.value_small Y
    (show 0 < a.weight Y * min (ε^2) ε by positivity)
  obtain ⟨s,hs,hr⟩ := P.rad_small hY hT (show 0 < min (ρ^2) ρ by positivity)
  exact ⟨s,fun _ ht ↦ P.stay hY hT he hs ht (h _ (rad_dist hρ hr))⟩

lemma uniform_stability (a : Rates) {Y ε : ℝ} (hY : 1 ≤ Y) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y z v d η : ℝ → ℝ, Path a x y z v d η → Box Y x y z v →
      dist (pack (x 0) (y 0) (z 0) (v 0) (η 0)) center < ρ →
      ∀ t, 0 ≤ t → dist (pack (x t) (y t) (z t) (v t) (η t)) center < ε := by
  have hw := a.weight_pos (show 0 < Y by linarith)
  obtain ⟨ρ,hρ,h⟩ := a.value_small Y (show 0 < a.weight Y*min (ε^2) ε by positivity)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (a.offset_cont.continuousAt (x:=center)) (1/2) (by norm_num)
  have hn := a.hn
  have hq := a.hq
  refine ⟨min ρ (min δ (a.q/(4*a.n))),by positivity,?_⟩
  intro x y z v d η P hb hi t ht
  obtain ⟨h1,h23⟩ := lt_min_iff.mp hi
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h23
  specialize hd h2
  rw [a.offset_center,Real.dist_eq,sub_zero] at hd
  have hd0 : |d 0| ≤ 1/2 := by rw [P.shiftEq 0 le_rfl]; exact hd.le
  have hη0 : |η 0| ≤ a.q/(4*a.n) := by
    have h4 := (dist_pi_lt_iff (show 0 < a.q/(4*a.n) by positivity)).mp h3 4
    simpa [Real.dist_eq, pack, center] using h4.le
  exact P.stay hb (P.small_of_init hη0 hd0) he le_rfl ht (h _ h1)

/-! ## Existence, admissible constants, and the affine coordinate change. -/

lemma positive_slope {m δ r b : ℝ} (hm : 0 < m) (hd : 0 ≤ δ)
    (hr : 0 < r) (hb : 0 < b) :
    r*b/(b+m) < m+δ+r := by
  have hp : 0 < b+m := by positivity
  rw [div_lt_iff₀ hp]
  linarith only [mul_pos hm hp, mul_nonneg hd hp.le, mul_pos hr hm]

lemma exists_point {P : Params} (hp : P.Legal) (hr : 1 < R0 P) :
    ∃ e : State, EndemicEq P e := by
  obtain ⟨hl,hl',hu,hv,hm,hn,hd,h1,h2⟩ := hp
  let a := P.muh+P.delt+P.r1
  let b := P.r2+P.muh
  let c := a-P.r1*P.r2/b
  let J := a*P.muv/(P.betav*P.betah*P.Lamv)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := sub_pos.mpr (positive_slope hm hd h1 h2)
  have hJ : 0 < J := by unfold J; positivity
  have hn0 : 0 < P.Lamh-P.muh*J*P.muv := by
    have h0 := (Real.lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)).mp hr
    change (1:ℝ)^2 < P.betah*P.betav*P.Lamh*P.Lamv/(P.muh*P.muv^2*a) at h0
    unfold J
    field_simp at h0 ⊢
    linarith only [h0]
  let I := (P.Lamh-P.muh*J*P.muv)/(c+P.muh*J*P.betah)
  let S := J*(P.muv+P.betah*I)
  let X := P.Lamv/(P.muv+P.betah*I)
  let Z := P.betah*X*I/P.muv
  let R := P.r1*I/b
  have hI : 0 < I := div_pos hn0 (by positivity)
  have hS : 0 < S := by unfold S; positivity
  have hX : 0 < X := by unfold X; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hR : 0 < R := by unfold R; positivity
  have hi : I*(c+P.muh*J*P.betah) = P.Lamh-P.muh*J*P.muv :=
    div_mul_cancel₀ _ (by positivity)
  have hsi : P.betav*Z*S = a*I := by
    unfold Z X S J
    field_simp
  have hri : b*R = P.r1*I := mul_div_cancel₀ _ hb.ne'
  have hxi : X*(P.muv+P.betah*I) = P.Lamv := div_mul_cancel₀ _ (by positivity)
  have hzi : P.muv*Z = P.betah*X*I := mul_div_cancel₀ _ hn.ne'
  have hci : c*I = a*I-P.r2*R := by
    unfold c R
    ring
  have hs : P.muh*S + c*I = P.Lamh := by unfold S; linarith only [hi]
  refine ⟨![S,I,R,X,Z],?_,?_⟩
  · ext i
    fin_cases i
    · change P.Lamh-P.betav*Z*S-P.muh*S+P.r2*R = 0
      linarith only [hsi,hci,hs]
    · change P.betav*Z*S-a*I = 0
      linarith only [hsi]
    · change P.r1*I-b*R = 0
      linarith only [hri]
    · change P.Lamv-P.betah*X*I-P.muv*X = 0
      linarith only [hxi]
    · change P.betah*X*I-P.muv*Z = 0
      linarith only [hzi]
  · intro i
    fin_cases i <;> simp [hS,hI,hR,hX,hZ]

lemma mk_coefs {m δ r t k : ℝ} (hm : 0 < m) (hd : 0 ≤ δ) (hr : 0 < r)
    (ht : 0 < t) (hk : 0 < k) :
    Coefs k (k*(1+(r+δ)/(t+m))) (k*δ*t/((t+m)*m)) (k*m/(t+m)) := by
  have hb : 0 < t+m := by positivity
  constructor
  · positivity
  · rw [div_lt_iff₀ hb]; nlinarith
  · have hh : 0 < (r+δ)/(t+m) := by positivity
    nlinarith
  · positivity
  · field_simp
    linarith only [show 0 ≤ k^2*r*t by positivity,show 0 ≤ r*t by positivity]

def dataOf {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) : Rates :=
  let k := e 1/e 0
  let b := P.r2+P.muh
  { k := k, A := k*(1+(P.r1+P.delt)/b), B := k*P.delt*P.r2/(b*P.muh),
    C := k*P.muh/b, m := P.muh, n := P.muv, p := k*(P.muh+P.delt+P.r1),
    q := P.betah*e 1, g := k*(P.r1*P.r2/b), b := b,
    co := mk_coefs hp.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2 (div_pos (he.2 1) (he.2 0)),
    bg := by
      obtain ⟨_,_,_,_,hm,_,_,h1,h2⟩ := hp
      have hk : 0 < k := div_pos (he.2 1) (he.2 0)
      unfold b
      positivity,
    pg := by
      obtain ⟨_,_,_,_,hm,_,hd,h1,h2⟩ := hp
      exact mul_lt_mul_of_pos_left (positive_slope hm hd h1 h2) (div_pos (he.2 1) (he.2 0)),
    hm := hp.2.2.2.2.1, hn := hp.2.2.2.2.2.1,
    hq := mul_pos hp.2.2.1 (he.2 1), hb := add_pos hp.2.2.2.2.2.2.2.2 hp.2.2.2.2.1,
    ck := div_mul_cancel₀ _ (add_pos hp.2.2.2.2.2.2.2.2 hp.2.2.2.2.1).ne' }

def coord (e u : State) : Vec :=
  pack (u 0/e 0) (u 1/e 1) (u 4/e 4) (u 2/e 2-1) ((u 3+u 4-e 3-e 4)/e 3)

def uncoord (e : State) (w : Vec) : State :=
  ![e 0*w 0, e 1*w 1, e 2*(1+w 3), e 3*(1+w 4)+e 4-e 4*w 2, e 4*w 2]

lemma coord_cont (e : State) : Continuous (coord e) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coord,pack] <;> fun_prop

lemma uncoord_cont (e : State) : Continuous (uncoord e) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [uncoord] <;> fun_prop

lemma coord_center {e : State} (he : InInterior e) : coord e e = center := by
  ext i
  have h0 := (he 0).ne'
  have h1 := (he 1).ne'
  have h2 := (he 2).ne'
  have h4 := (he 4).ne'
  fin_cases i <;> simp [coord,center,pack,h0,h1,h2,h4]

lemma uncoord_center (e : State) : uncoord e center = e := by
  ext i
  fin_cases i <;> simp [uncoord,center,pack]

lemma uncoord_coord {e : State} (he : InInterior e) (u : State) : uncoord e (coord e u) = u := by
  have h0 := (he 0).ne'
  have h1 := (he 1).ne'
  have h2 := (he 2).ne'
  have h3 := (he 3).ne'
  have h4 := (he 4).ne'
  ext i
  fin_cases i <;> simp [uncoord,coord,pack,h0,h1,h2,h3,h4] <;> field_simp; ring

lemma offset_identity {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e)
    (x y z v : ℝ) :
    let a := dataOf hp he
    a.m*(1-x)+a.p*(1-x*z)+a.g*v + a.k*(a.p/a.k*(x*z-y)) +
      (a.A-a.k)*(a.b*(y-1-v)) = -a.m*((x-1+a.k*(y-1)+(a.A-a.k)*v)+a.B*v) := by
  have h0 := he.2 0
  have h1 := he.2 1
  have hm := hp.2.2.2.2.1
  have hr := hp.2.2.2.2.2.2.2.2
  dsimp [dataOf]
  field_simp
  ring

/-! ## Conversion from an integral curve of the original field to the normalized equations. -/

lemma coord_identity {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) (u : State) :
    let a := dataOf hp he
    let w := coord e u
    field P u 0/e 0 = a.m*(1-w 0)+a.p*(1-w 0*w 2)+a.g*w 3 ∧
    field P u 1/e 1 = a.p/a.k*(w 0*w 2-w 1) ∧
    field P u 4/e 4 = a.n*(w 1-w 2)-a.q*w 1*(w 2-1)+a.n*w 4*w 1 ∧
    field P u 2/e 2 = a.b*(w 1-1-w 3) ∧
    (field P u 3+field P u 4)/e 3 = -a.n*w 4 := by
  let a := dataOf hp he
  have hs := he.2 0
  have hi := he.2 1
  have hr := he.2 2
  have hx := he.2 3
  have hz := he.2 4
  have hm := hp.2.2.2.2.1
  have hb := hp.2.2.2.2.2.2.2.2
  have h0 : P.Lamh-P.betav*e 4*e 0-P.muh*e 0+P.r2*e 2 = 0 := congrFun he.1 0
  have h1 : P.betav*e 4*e 0-(P.muh+P.delt+P.r1)*e 1 = 0 := congrFun he.1 1
  have h2 : P.r1*e 1-(P.r2+P.muh)*e 2 = 0 := congrFun he.1 2
  have h3 : P.Lamv-P.betah*e 3*e 1-P.muv*e 3 = 0 := congrFun he.1 3
  have h4 : P.betah*e 3*e 1-P.muv*e 4 = 0 := congrFun he.1 4
  have hp' : a.p = P.betav*e 4 := by
    dsimp [a,dataOf]
    field_simp
    linarith only [h1]
  have hg' : a.g = P.r2*e 2/e 0 := by
    dsimp [a,dataOf]
    field_simp
    linarith only [h2,congrArg (fun z ↦ P.r2*z) h2]
  have hn' : P.muv = P.betah*e 3*e 1/e 4 := by
    rw [eq_div_iff hz.ne']
    linarith only [h4]
  have hr' : P.r1 = (P.r2+P.muh)*e 2/e 1 := by
    rw [eq_div_iff hi.ne']
    linarith only [h2]
  have ha' : P.muh+P.delt+P.r1 = P.betav*e 4*e 0/e 1 := by
    rw [eq_div_iff hi.ne']
    linarith only [h1]
  have hl' : P.Lamh = P.betav*e 4*e 0+P.muh*e 0-P.r2*e 2 := by linarith only [h0]
  have hv' : P.Lamv = P.muv*(e 3+e 4) := by linarith only [h3,h4]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hp',hg']
    change (P.Lamh-P.betav*u 4*u 0-P.muh*u 0+P.r2*u 2)/e 0 =
      P.muh*(1-u 0/e 0)+P.betav*e 4*(1-u 0/e 0*(u 4/e 4))+P.r2*e 2/e 0*(u 2/e 2-1)
    rw [hl']
    field_simp
    ring
  · rw [hp']
    change (P.betav*u 4*u 0-(P.muh+P.delt+P.r1)*u 1)/e 1 =
      P.betav*e 4/(e 1/e 0)*(u 0/e 0*(u 4/e 4)-u 1/e 1)
    rw [ha']
    field_simp
  · change (P.betah*u 3*u 1-P.muv*u 4)/e 4 =
      P.muv*(u 1/e 1-u 4/e 4)-P.betah*e 1*(u 1/e 1)*(u 4/e 4-1)+
      P.muv*((u 3+u 4-e 3-e 4)/e 3)*(u 1/e 1)
    rw [hn']
    field_simp
    ring
  · change (P.r1*u 1-(P.r2+P.muh)*u 2)/e 2 = (P.r2+P.muh)*(u 1/e 1-1-(u 2/e 2-1))
    rw [hr']
    field_simp
    ring
  · change ((P.Lamv-P.betah*u 3*u 1-P.muv*u 3)+(P.betah*u 3*u 1-P.muv*u 4))/e 3 =
      -P.muv*((u 3+u 4-e 3-e 4)/e 3)
    rw [hv']
    ring

def comp (e : State) (u : ℝ → State) (i : Fin 5) (t : ℝ) := coord e (u t) i

lemma to_path {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e)
    {u : ℝ → State} (hu : ForwardSolution P u) :
    Path (dataOf hp he) (comp e u 0) (comp e u 1) (comp e u 2) (comp e u 3)
      (fun t ↦ (dataOf hp he).offset (coord e (u t))) (comp e u 4) := by
  let a := dataOf hp he
  let w := comp e u
  have h (t : ℝ) (ht : 0 ≤ t) (i : Fin 5) :
      HasDerivWithinAt (fun s ↦ u s i) (field P (u t) i) (Ici 0) t :=
    (hasDerivWithinAt_pi.mp (hu.1 t ht)) i
  have dx (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (w 0)
      (a.m*(1-w 0 t)+a.p*(1-w 0 t*w 2 t)+a.g*w 3 t) (Ici 0) t := by
    convert! (h t ht 0).div_const (e 0) using 1
    exact (coord_identity hp he (u t)).1.symm
  have dy (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (w 1)
      (a.p/a.k*(w 0 t*w 2 t-w 1 t)) (Ici 0) t := by
    convert! (h t ht 1).div_const (e 1) using 1
    exact (coord_identity hp he (u t)).2.1.symm
  have dv (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (w 3)
      (a.b*(w 1 t-1-w 3 t)) (Ici 0) t := by
    convert! ((h t ht 2).div_const (e 2)).sub_const 1 using 1
    exact (coord_identity hp he (u t)).2.2.2.1.symm
  refine ⟨fun t ht ↦ div_pos (hu.2 t ht 0) (he.2 0),
    fun t ht ↦ div_pos (hu.2 t ht 1) (he.2 1),
    fun t ht ↦ div_pos (hu.2 t ht 4) (he.2 4),?_,fun _ _ ↦ rfl,dx,dy,?_,dv,?_,?_⟩
  · intro t ht
    change -1 ≤ u t 2/e 2-1
    linarith [div_pos (hu.2 t ht 2) (he.2 2)]
  · intro t ht
    convert! (h t ht 4).div_const (e 4) using 1
    exact (coord_identity hp he (u t)).2.2.1.symm
  · intro t ht
    have dd := (((dx t ht).sub_const 1).add (((dy t ht).sub_const 1).const_mul a.k)).add
      ((dv t ht).const_mul (a.A-a.k))
    convert! dd using 1
    exact (offset_identity hp he (w 0 t) (w 1 t) (w 2 t) (w 3 t)).symm
  · intro t ht
    have de := ((((h t ht 3).add (h t ht 4)).sub_const (e 3)).sub_const (e 4)).div_const (e 3)
    convert! de using 1
    exact (coord_identity hp he (u t)).2.2.2.2.symm

/-! ## Uniform bounds from the two sums, return to the original metric, and uniqueness. -/

def totalLeft (P : Params) (e : State) (R : ℝ) :=
  e 0+e 1+e 2+3*R+P.Lamh/P.muh

def totalRight (P : Params) (e : State) (R : ℝ) :=
  e 3+e 4+2*R+P.Lamv/P.muv

def size (P : Params) (e : State) (R : ℝ) :=
  1+totalLeft P e R/e 0 +totalLeft P e R/e 1 +totalLeft P e R/e 2 +
    totalRight P e R/e 4

lemma size_ge {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e)
    {R : ℝ} (hr : 0 < R) : 1 ≤ size P e R := by
  obtain ⟨hl,hv,_,_,hm,hn,_⟩ := hp
  have h0 := he.2 0
  have h1 := he.2 1
  have h2 := he.2 2
  have h3 := he.2 3
  have h4 := he.2 4
  have hx : 0 < totalLeft P e R := by unfold totalLeft; positivity
  have hy : 0 < totalRight P e R := by unfold totalRight; positivity
  unfold size
  linarith only [div_pos hx h0, div_pos hx h1,div_pos hx h2,div_pos hy h4]

lemma bounded_box {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e)
    {u : ℝ → State} (hu : ForwardSolution P u)
    {R : ℝ} (hr : 0 < R) (hR : dist (u 0) e < R) :
    Box (size P e R) (comp e u 0) (comp e u 1) (comp e u 2) (comp e u 3) := by
  have hY := size_ge hp he hr
  obtain ⟨hl,hv,_,_,hm,hn,hd,_⟩ := hp
  have h0 := he.2 0
  have h1 := he.2 1
  have h2 := he.2 2
  have h3 := he.2 3
  have h4 := he.2 4
  have hi (i : Fin 5) : u 0 i < e i+R := by
    have hh := (dist_pi_lt_iff hr).mp hR i
    rw [Real.dist_eq,abs_lt] at hh
    linarith
  have h (t : ℝ) (ht : 0 ≤ t) (i : Fin 5) :
      HasDerivWithinAt (fun s ↦ u s i) (field P (u t) i) (Ici 0) t :=
    (hasDerivWithinAt_pi.mp (hu.1 t ht)) i
  let L := totalLeft P e R
  let M := totalRight P e R
  have hL : u 0 0+u 0 1+u 0 2 ≤ L := by
    unfold L totalLeft
    linarith only [hi 0,hi 1,hi 2,div_pos hl hm]
  have hM : u 0 3+u 0 4 ≤ M := by
    unfold M totalRight
    linarith only [hi 3,hi 4,div_pos hv hn]
  have hl' : P.Lamh ≤ P.muh*L := by
    have hb : P.Lamh/P.muh ≤ L := by unfold L totalLeft; linarith
    simpa [mul_comm] using (div_le_iff₀ hm).mp hb
  have hv' : P.Lamv ≤ P.muv*M := by
    have hb : P.Lamv/P.muv ≤ M := by unfold M totalRight; linarith
    simpa [mul_comm] using (div_le_iff₀ hn).mp hb
  have hlb := linear_upper (f:=fun t ↦ u t 0+u t 1+u t 2) (c:=P.muh) hL (by
    intro t ht
    refine ⟨_,((h t ht 0).add (h t ht 1)).add (h t ht 2),?_⟩
    simp [field]
    linarith only [hl',mul_nonneg hd (hu.2 t ht 1).le])
  have hrb := linear_upper (f:=fun t ↦ u t 3+u t 4) (c:=P.muv) hM (by
    intro t ht
    refine ⟨_,(h t ht 3).add (h t ht 4),?_⟩
    simp [field]
    linarith only [hv'])
  refine ⟨hY,?_⟩
  intro t ht
  have hc0 := hu.2 t ht 0
  have hc1 := hu.2 t ht 1
  have hc2 := hu.2 t ht 2
  have hc3 := hu.2 t ht 3
  have hc4 := hu.2 t ht 4
  have hL0 : 0 < L := by linarith only [hlb t ht,hc0,hc1,hc2]
  have hM0 : 0 < M := by linarith only [hrb t ht,hc3,hc4]
  have hL1 : 0 < L/e 0 := by positivity
  have hL2 : 0 < L/e 1 := by positivity
  have hL3 : 0 < L/e 2 := by positivity
  have hM1 : 0 < M/e 4 := by positivity
  have hS : size P e R = 1+L/e 0+L/e 1+L/e 2+M/e 4 := rfl
  have hLx := div_le_div_of_nonneg_right (show u t 0 ≤ L by linarith [hlb t ht]) h0.le
  have hLy := div_le_div_of_nonneg_right (show u t 1 ≤ L by linarith [hlb t ht]) h1.le
  have hLv := div_le_div_of_nonneg_right (show u t 2 ≤ L by linarith [hlb t ht]) h2.le
  have hMz := div_le_div_of_nonneg_right (show u t 4 ≤ M by linarith [hrb t ht]) h4.le
  change u t 0/e 0 ≤ _ ∧ u t 1/e 1 ≤ _ ∧ u t 4/e 4 ≤ _ ∧ |u t 2/e 2-1| ≤ _
  rw [abs_le]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [hS,hY,hL1,hL2,hL3,hM1,hLx,hLy,hLv,hMz,div_pos hc2 h2]

lemma pack_comp (e : State) (u : ℝ → State) (t : ℝ) :
    pack (comp e u 0 t) (comp e u 1 t) (comp e u 2 t) (comp e u 3 t) (comp e u 4 t) =
      coord e (u t) := rfl

lemma attracts {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) :
    GloballyAttracting P e := by
  intro u hu
  have hr : 0 < dist (u 0) e+1 := by positivity
  have hb := bounded_box hp he hu hr (by linarith)
  have hc : Tendsto (fun t ↦ coord e (u t)) atTop (𝓝 center) := (to_path hp he hu).converge hb
  have ht := ((uncoord_cont e).tendsto center).comp hc
  rw [uncoord_center] at ht
  exact ht.congr' (Eventually.of_forall (fun t ↦ uncoord_coord he.2 (u t)))

lemma stable {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) :
    LyapunovStable P e := by
  intro ε hε
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp
    ((uncoord_cont e).continuousAt (x:=center)) ε hε
  obtain ⟨δ,hδ,hst⟩ := uniform_stability (dataOf hp he) (size_ge hp he (show (0:ℝ)<1 by norm_num)) hρ
  obtain ⟨D,hD,hc⟩ := Metric.continuousAt_iff.mp ((coord_cont e).continuousAt (x:=e)) δ hδ
  refine ⟨min D 1,by positivity,?_⟩
  intro u hu h0 t ht
  obtain ⟨h0',h1⟩ := lt_min_iff.mp h0
  have hi := hc h0'
  rw [coord_center he.2] at hi
  have hb := bounded_box hp he hu (by norm_num : (0:ℝ)<1) h1
  have h2 : dist (coord e (u t)) center < ρ := hst _ _ _ _ _ _ (to_path hp he hu) hb hi t ht
  have h3 := h h2
  rw [uncoord_center, uncoord_coord he.2] at h3
  exact h3

lemma unique_point {P : Params} (hp : P.Legal) (hr : 1 < R0 P) :
    ∃! e : State, EndemicEq P e := by
  obtain ⟨e,he⟩ := exists_point hp hr
  refine ⟨e,he,?_⟩
  intro v hv
  have hv' : ForwardSolution P (fun _ ↦ v) := by
    refine ⟨?_,fun _ _ ↦ hv.2⟩
    intro t ht
    change HasDerivWithinAt (fun _ : ℝ ↦ v) (field P v) (Ici 0) t
    rw [hv.1]
    exact hasDerivWithinAt_const _ _ _
  exact tendsto_nhds_unique tendsto_const_nhds (attracts hp he _ hv')

end Stability

theorem proof : type_of% @Bio.ross_macdonald_waning_immunity_global_stability.statement := by
  intro P hp hr
  exact ⟨Stability.unique_point hp hr,
    fun _ he ↦ ⟨Stability.stable hp he,Stability.attracts hp he⟩⟩

end Bio.ross_macdonald_waning_immunity_global_stability

end
