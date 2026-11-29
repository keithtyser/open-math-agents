import BinaryIndexBudget

/-! # Five-adic cost per prime divisor of the half-index

Let n be unitary perfect. Suppose 5 is the only repeated odd prime and
e = v₅(n) > 2 is two modulo four. Let N count the distinct prime divisors
of v₂(n)/2. Then 57N ≤ e+31, 34N ≤ e+7, and 26N+1 ≤ e.

The half-factor balances and the proof that both half charges are positive
come from kaleidoKurt's research team. This file imports its unmodified
BinaryIndexBudget.lean and, through it, EvenComponentBudget.lean at
https://github.com/kaleidoKurt/open-math-agents/tree/5d2749d54cfcb5b3ccac428993dadb0760e960d1/research/erdos1052-five-classification
Their work builds on the registered proofs of Adam M. Carter and
PianothShaveck and the inequalities of S. W. Graham.

The bounds with coefficients 26 and 34 adapt the calculation in
SplitBudgetFloor.lean to each prime index. The proof with coefficient 57
uses U = 2ⁱ5ᵗ/2ᵐ for each half. Then (128/125)ᵗU³ is an integral power
of two. It is at least 2, and at least 4 when the half contains 3.
Multiplying these bounds applies the mass cap once for all indices.
-/

open private AurifPure.primitivePart AurifPure.part_eq AurifPure.no_five_part
  AurifPure.parts_coprime from BinaryIndexBudget


namespace LocalizedFloor
open TwoSeed AurifPure

def lg (t : ℕ) := (5^t).log2
def L (t : ℕ) : ℚ := 5^t / 2^(lg t)

theorem table_one : ∀t:Fin 35, 1 ≤ L t.val ∧ L t.val/2 < 511/512 := by
  decide +kernel

theorem table_two : ∀t u:Fin 27, 0<t.val → 0<u.val → t.val+u.val ≤ 26 →
    L t.val*L u.val ≤ (13/8)*(513/512)^2 →
    (L t.val ≥ (4/3)*(511/512) ∨ L u.val ≥ (4/3)*(511/512) ∨
      L t.val*L u.val ≤ (39/32)*(513/512)^2) → False := by decide +kernel

theorem band {h : ℕ} (large : 10 ≤ h) (side : Bool) :
    511*2^(2*h+1) ≤ 512*half h side ∧ 512*half h side ≤ 513*2^(2*h+1) := by
  let b := 2^h
  have lb : 1024 ≤ b := Nat.pow_le_pow_right (by decide : 0<2) large
  have y : 2^(2*h+1)=2*b^2 := by rw [pow_succ,show 2*h=h*2 by omega,pow_mul];change b^2*2=_;ring
  have bh : 2^(h+1)=2*b := by rw [pow_succ];ring
  have bb := Nat.mul_le_mul_left b lb
  rw [y]
  cases side with
  | false =>
    change _ ≤ 512*(1+2^(h+1)*(b-1)) ∧ 512*(1+2^(h+1)*(b-1)) ≤ _
    rw [bh]
    have sub : b-1+1=b := by omega
    have eq := congrArg (b*·) sub
    constructor <;> nlinarith only [bb,lb,eq]
  | true =>
    change _ ≤ 512*(1+2^(h+1)*(b+1)) ∧ 512*(1+2^(h+1)*(b+1)) ≤ _
    rw [bh]
    constructor <;> nlinarith only [bb,lb]

theorem calibrate {h i t : ℕ} {S : Finset ℕ} (large : 10 ≤ h) (side : Bool)
    (ps : ∀p∈S,p.Prime ∧ p≠2) (cap : mass S ≤ 13/8)
    (E : half h side*up S=2^i*5^t*down S) (ts : t ≤ 34) :
    0<t ∧ mass S*(511/512) ≤ L t ∧ L t ≤ mass S*(513/512) := by
  have tp : 0<t := by
    by_contra! z
    have tz : t=0 := by omega
    exact pure_half_impossible large ps cap side (by simpa [tz] using E)
  have spos (p : ℕ) (hp : p∈S) := (ps p hp).1.pos
  have dn : (0:ℚ)<down S := by exact_mod_cast pos_down spos
  let m := 2*h+1
  let D : ℚ := (2:ℚ)^m
  let H : ℚ := half h side
  let Y : ℚ := (2:ℚ)^i*5^t
  have Dp : 0<D := by dsimp [D];positivity
  obtain ⟨lb,ub⟩ := band large side
  have lower : 511/512*D ≤ H := by
    have h : 511*D ≤ 512*H := by dsimp [D,H,m];exact_mod_cast lb
    linarith
  have upper : H ≤ 513/512*D := by
    have h : 512*H ≤ 513*D := by dsimp [D,H,m];exact_mod_cast ub
    linarith
  have ev : H*mass S=Y := by
    rw [mass_eq spos]
    field_simp
    dsimp [H,Y]
    exact_mod_cast (show half h side*up S=down S*(2^i*5^t) by rw [E];ring)
  have one : 1 ≤ mass S := by simpa [mass] using submass (Finset.empty_subset S)
  have lo := mul_le_mul_of_nonneg_right lower (show 0 ≤ mass S by linarith)
  have hi := mul_le_mul_of_nonneg_right upper (show 0 ≤ mass S by linarith)
  rw [ev] at lo hi
  have norms := table_one ⟨t,by omega⟩
  change 1 ≤ L t ∧ L t/2 < 511/512 at norms
  have V : Y=(2:ℚ)^(i+lg t)*L t := by
    dsimp [Y,L];rw [pow_add];field_simp
  have eq : i+lg t=m := by
    rcases lt_trichotomy (i+lg t) m with sl|sq|sb
    · have d := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show i+lg t+1 ≤ m by omega)
      rw [pow_succ] at d
      change _ ≤ D at d
      have c := mul_le_mul_of_nonneg_right d (show 0 ≤ L t by linarith [norms.1])
      rw [V] at lo
      have l := mul_le_mul_of_nonneg_right one (show 0 ≤ 511/512*D by positivity)
      have k := mul_lt_mul_of_pos_right norms.2 Dp
      nlinarith only [c,lo,l,k]
    · exact sq
    · have d := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show m+1 ≤ i+lg t by omega)
      rw [pow_succ] at d
      change D*2 ≤ _ at d
      have c := mul_le_mul_of_nonneg_left norms.1 (show (0:ℚ) ≤ 2^(i+lg t) by positivity)
      rw [V] at hi
      have u := mul_le_mul_of_nonneg_right cap (show 0 ≤ 513/512*D by positivity)
      nlinarith only [c,d,hi,u,Dp]
  rw [V,eq] at lo hi
  change 511/512*D*mass S ≤  D*L t at lo
  change D*L t ≤ 513/512*D*mass S at hi
  refine ⟨tp,?_,?_⟩
  · apply le_of_mul_le_mul_left (a:=D) _ Dp
    linarith
  · apply le_of_mul_le_mul_left (a:=D) _ Dp
    linarith


theorem table_no_three : ∀ t u : Fin 35, 0 < t.val → 0 < u.val → t.val+u.val ≤ 34 →
    L t.val*L u.val ≤ (39/32)*(513/512)^2 → False := by decide +kernel

end LocalizedFloor

namespace LocalizedFloor
open TwoSeed AurifPure

theorem primitive_pair_floor {F : Finset ℕ} {h i t : ℕ} (large : 10 ≤ h)
    (ps : ∀ p ∈ F, p.Prime ∧ p ≠ 2)
    (cap : mass F ≤ 13/8) (absentCap : 3 ∉ F → mass F ≤ 39/32)
    (E : AurifPure.primitivePart (2*h+1) * up F = 2^i * 5^t * down F) :
    26 ≤ t ∧ (3 ∉ F → 34 ≤ t) := by
  by_cases enough : 34 ≤ t
  · exact ⟨by omega,fun _ => enough⟩
  have eq := AurifPure.part_eq (p := 2*h+1) (show Odd (2*h+1) from ⟨h,rfl⟩)
  have restored : half h false * half h true * up F = 2^i * 5^(t+1) * down F := by
    rw [half_product,←eq,pow_succ]
    calc
      _ = 5 * (AurifPure.primitivePart (2*h+1) * up F) := by ring
      _ = _ := by rw [E]; ring
  obtain ⟨C,D,X,Y,dis,un,ec,ed,xy⟩ := split F ps _ _ _ restored
  obtain ⟨ic,tc,rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X∣2^i*5^(t+1))
  obtain ⟨id,td,rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^ic*5^tc) : Y∣2^i*5^(t+1))
  have vs := congrArg (fun x : ℕ => x.factorization 5) xy
  simp only [Nat.factorization_mul (by positivity : 2^ic*5^tc≠0) (by positivity : 2^id*5^td≠0),
    Finsupp.add_apply,v5] at vs
  have fc : C⊆F := un ▸ Finset.subset_union_left
  have fd : D⊆F := un ▸ Finset.subset_union_right
  obtain ⟨tc0,lc,uc⟩ := calibrate large false (fun p hp => ps p (fc hp)) ((submass fc).trans cap)
    ec (by omega)
  obtain ⟨td0,ld,ud⟩ := calibrate large true (fun p hp => ps p (fd hp)) ((submass fd).trans cap)
    ed (by omega)
  have cm : 1 ≤ mass C := by simpa [mass] using submass (Finset.empty_subset C)
  have fg : mass C*mass D=mass F := by rw [←un];exact (Finset.prod_union dis).symm
  have cd := mul_le_mul uc ud (by linarith [ld] : 0 ≤ L td) (by linarith : 0 ≤ mass C*(513/512))
  have mult : L tc*L td ≤ mass F*(513/512)^2 := by rw [←fg];nlinarith only [cd]
  have threewt (S : Finset ℕ) (h3 : 3 ∈ S) : 4/3 ≤ mass S := by
    have g := submass (Finset.singleton_subset_iff.mpr h3)
    norm_num [mass,wt] at g ⊢
    exact g
  constructor
  · by_contra! bad
    apply table_two ⟨tc,by omega⟩ ⟨td,by omega⟩ tc0 td0 (show tc+td≤26 by omega) (mult.trans (by gcongr))
    by_cases h3 : 3 ∈ F
    · rw [←un] at h3
      rcases Finset.mem_union.mp h3 with a|a
      · exact Or.inl (by change 4/3*(511/512) ≤ L tc; linarith [threewt C a])
      · exact Or.inr (Or.inl (by change 4/3*(511/512) ≤ L td; linarith [threewt D a]))
    · exact Or.inr (Or.inr (mult.trans (by gcongr; exact absentCap h3)))
  · intro h3
    exact False.elim (table_no_three ⟨tc,by omega⟩ ⟨td,by omega⟩ tc0 td0 (show tc+td≤34 by omega)
      (mult.trans (by gcongr; exact absentCap h3)))

end LocalizedFloor

namespace LocalizedFloor
open TwoSeed AurifPure

theorem pack_cost (L : List ℕ) {R a s : ℕ} {F : Finset ℕ}
    (ps : ∀ p ∈ F,p.Prime ∧ p≠2) (D : L.prod ∣ R) (E : R*up F=2^a*5^s*down F)
    (cost : ∀ d∈L, ∀ T ⊆ F, ∀ i t : ℕ, d*up T=2^i*5^t*down T →
      26 ≤ t ∧ (3 ∉ T → 34 ≤ t)) :
    26*L.length ≤ s ∧ 34*L.length ≤ s+(if 3 ∈ F then 8 else 0) := by
  classical
  induction L generalizing R a s F with
  | nil => simp
  | cons d L ih =>
    obtain ⟨v,hv⟩ := D
    have ed : d*(L.prod*v)*up F=2^a*5^s*down F := by
      simpa only [hv,List.prod_cons,Nat.mul_assoc] using E
    obtain ⟨A,B,X,Y,dis,cover,ex,ey,xy⟩ := split F ps d (L.prod*v) (2^a*5^s) ed
    obtain ⟨i,j,rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X ∣ 2^a*5^s)
    obtain ⟨u,w,rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^i*5^j) : Y ∣ 2^a*5^s)
    have eq : 2^(i+u)*5^(j+w)=2^a*5^s := by simpa [pow_add,mul_mul_mul_comm] using xy
    have ve := congrArg (fun t : ℕ => t.factorization 5) eq
    simp only [v5] at ve
    have sa : A⊆F := cover ▸ Finset.subset_union_left
    have sb : B⊆F := cover ▸ Finset.subset_union_right
    obtain ⟨c,c'⟩ := cost d (by simp) A sa i j ex
    obtain ⟨tail,tail'⟩ := ih (fun r hr => ps r (sb hr)) (dvd_mul_right L.prod v) ey
      (fun t ht S sub v w ee => cost t (by simp [ht]) S (sub.trans sb) v w ee)
    simp only [List.length_cons]
    constructor
    · omega
    · by_cases af : 3 ∈ A
      · have nb := Finset.disjoint_left.mp dis af
        simp only [if_neg nb] at tail'
        simp only [if_pos (sa af)]
        omega
      · have first := c' af
        by_cases bf : 3 ∈ B
        · simp only [if_pos bf] at tail'
          simp only [if_pos (sb bf)]
          omega
        · simp only [if_neg bf] at tail'
          omega

theorem large_index_cost {F H : Finset ℕ} {k i s : ℕ}
    (ko : Odd k) (ps : ∀ p ∈ F,p.Prime ∧ p ≠ 2)
    (cap : mass F ≤ 13/8) (absence : ∀ T ⊆ F, 3 ∉ T → mass T ≤ 39/32)
    (E : (4^k+1)*up F=2^i*5^(s+1)*down F)
    (good : ∀ p ∈ H, p.Prime ∧ 23 ≤ p ∧ p ∣ k) :
    26*H.card ≤ s ∧ 34*H.card ≤ s+(if 3 ∈ F then 8 else 0) := by
  classical
  have ko2 := Nat.odd_iff.mp ko
  have parts (p : ℕ) (hp : p ∈ H) : AurifPure.primitivePart p ∣ 4^k+1 := by
    obtain ⟨pr,lg,d⟩ := good p hp
    have po := pr.odd_of_ne_two (by omega)
    have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z:=4) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_odd d ko2)
    apply (show AurifPure.primitivePart p ∣ 4^p+1 by rw [←AurifPure.part_eq po];exact dvd_mul_right _ _).trans
    simpa only [Nat.add_comm] using lift
  have dv := Finset.prod_dvd_of_isRelPrime (t:=H) (s:=AurifPure.primitivePart)
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
      (AurifPure.parts_coprime (good p hp).1 (good q hq).1 (good p hp).2.1 (good q hq).2.1 ne)) parts
  have no : Nat.Coprime 5 (∏p∈H,AurifPure.primitivePart p) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => Nat.prime_five.coprime_iff_not_dvd.mpr (AurifPure.no_five_part (good p hp).1 (good p hp).2.1))
  have five := show 5 ∣ 4^k+1 by simpa using ko.nat_add_dvd_pow_add_pow (x:=4) (y:=1)
  obtain ⟨U,hU⟩ := five
  have uv := no.mul_dvd_of_dvd_of_dvd (show 5 ∣ 4^k+1 from ⟨U,hU⟩) dv
  rw [hU] at uv E
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) uv
  have eq : U*up F=2^i*5^s*down F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using E
  let L := H.toList.map AurifPure.primitivePart
  have dp : L.prod ∣ U := by simpa [L,Finset.prod_map_toList] using div
  have ans := pack_cost L ps dp eq (fun x hx T sub b t et => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pp,pl,_⟩ := good p (Finset.mem_toList.mp hp)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have ident : 2*(p/2)+1=p := by omega
    apply primitive_pair_floor (h := p/2) (i := b) (by omega) (fun q hq => ps q (sub hq))
      ((submass sub).trans cap) (absence T sub)
    simpa only [ident] using et)
  simpa [L] using ans

end LocalizedFloor

namespace LocalizedFloor
open TwoSeed AurifPure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem without_three_cap {a e : ℕ} {P F G : Finset ℕ} (ps : ∀p∈P,p.Prime ∧ p≠2)
    (sp : Parts a e P F G) (he : e%4=2) (p3 : 3∈P) {T : Finset ℕ} (tf : T⊆F) (nt : 3∉T) :
    mass T ≤ 39/32 := by
  have gs := groups ps sp he
  rw [←sp.cover] at p3
  rcases Finset.mem_union.mp p3 with h|h
  · have sub : insert 3 T ⊆ F := Finset.insert_subset h tf
    have bound := (submass sub).trans (binary_cap ps sp he)
    have eq : mass (insert 3 T) = 4/3*mass T := by
      unfold mass
      rw [Finset.prod_insert nt]
      norm_num [wt]
    rw [eq] at bound
    linarith
  · have sub : ({3,7,13}:Finset ℕ)⊆G := Finset.insert_subset h gs
    have gm := submass sub
    have calcG : mass ({3,7,13}:Finset ℕ)=64/39 := by norm_num [mass,wt,Finset.prod_insert]
    rw [calcG] at gm
    have fm : 1 ≤ mass F := by simpa [mass] using submass (Finset.empty_subset F)
    obtain ⟨left,right⟩ := identities ps sp
    have total : ((1+1/(2:ℚ)^a)*mass F)*((1+1/(5:ℚ)^e)*mass G)=2 := by
      rw [left,right,pow_succ (2:ℚ)]; field_simp
    have x : (1:ℚ)≤1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
    have y : (1:ℚ)≤1+1/(5:ℚ)^e := le_add_of_nonneg_right (by positivity)
    have lx := mul_le_mul_of_nonneg_right x (by linarith : 0 ≤ mass F)
    have ly := mul_le_mul_of_nonneg_right y (by linarith : 0 ≤ mass G)
    simp only [one_mul] at lx ly
    have b := mul_le_mul lx ly (by linarith) (by linarith : 0 ≤ (1+1/(2:ℚ)^a)*mass F)
    rw [total] at b
    have p := mul_le_mul_of_nonneg_left gm (by linarith : 0 ≤ mass F)
    exact (submass tf).trans (by linarith)

/-- Every large prime divisor of the half-index charges distinct five-adic
units to the binary forest. At most one of the pieces can contain 3. -/
theorem actual_index_floor {n : ℕ} {F G : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) (b : Budget n F G) :
    let N := ((padicValNat 2 n/2).primeFactors.filter (fun p => 23 ≤ p)).card
    26*N ≤ units 5 F ∧ 34*N ≤ units 5 F+(if 3∈F then 8 else 0) := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 5
  let H := (a/2).primeFactors.filter (fun p => 23 ≤ p)
  change 26*H.card ≤ units 5 F ∧ 34*H.card ≤ units 5 F+(if 3∈F then 8 else 0)
  obtain ⟨ps,no5,E⟩ := setup hn hs
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have good (p : ℕ) (hp : p∈H) : p.Prime ∧ 23≤p ∧ p∣a/2 := by
    obtain ⟨prime,lg⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors prime,lg,Nat.dvd_of_mem_primeFactors prime⟩
  by_cases hsmall : H=∅
  · simp [hsmall]
  have ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr hsmall
  obtain ⟨_,lr,dr⟩ := good r hr
  have la := Nat.le_of_dvd (by omega : 0<a/2) dr
  obtain ⟨q,qP,dq,_⟩ := EvenMarkedThirteen.small_three ps E (show 10≤a by omega) (by omega) he
  obtain ⟨child,_,_,_,_,_,_,_⟩ := facts ps (hK5 e) E
  have pm := child 3 (by decide) (by decide) (by decide) q qP dq
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (hm : p∈F) := ps p (sub hm)
  obtain ⟨u,j,eq⟩ := b.partition.left
  have v := value (fun q hq => ⟨(PF q hq).1,fun (z:q=5) => no5 (sub (z ▸ hq))⟩)
    (by decide : Nat.Prime 5) (by positivity) (by positivity : 0<2^u*5^j) eq
  rw [v5,(seed_units ps E ha he).1] at v
  have base : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  apply large_index_cost (i := u) (Nat.odd_iff.mpr (by omega : (a/2)%2=1)) PF (binary_cap ps b.partition he)
    (fun T tf nt => without_three_cap ps b.partition he pm tf nt) _ good
  rw [base,show units 5 F+1=j by omega];exact eq

theorem large_index_five_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) :
    let N := ((padicValNat 2 n/2).primeFactors.filter (fun p => 23 ≤ p)).card
    26*N+1 ≤ n.factorization 5 ∧ 34*N ≤ n.factorization 5+7 := by
  obtain ⟨F,G,b⟩ := of_unitaryPerfect hn hs el he
  obtain ⟨rate,sharp⟩ := actual_index_floor hn hs el he b
  have sum := b.five_total
  by_cases h : 3∈F
  · simp only [if_pos h] at sharp
    dsimp only;omega
  · simp only [if_neg h] at sharp
    dsimp only;omega

end LocalizedFloor


namespace LocalizedFloor
open TwoSeed AurifPure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem small_index_excluded {n p : ℕ} {F G : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) (b : Budget n F G) (hp : p.Prime)
    (d : p∣padicValNat 2 n/2) : 23≤p := by
  by_contra! bad
  let a := padicValNat 2 n
  let e := n.factorization 5
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have odd := Nat.odd_iff.mpr (by omega : (a/2)%2=1)
  obtain ⟨ps,_,E⟩ := setup hn hs
  obtain ⟨_,_,uniq,exclusive,_,sqSucc,_,_⟩ := facts ps (hK5 e) E
  have abs13 : 13 ∉ F := fun h => Finset.disjoint_left.mp b.partition.dis h (groups ps b.partition he (by simp))
  have abs7 : 7 ∉ F := fun h => Finset.disjoint_left.mp b.partition.dis h (groups ps b.partition he (by simp))
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have pf (r : ℕ) (hr : r∈F) := ps r (sub hr)
  have big : 4^p+1 ∣ 2^a+1 := by
    have eq : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
    rw [←eq]
    obtain ⟨k,hk⟩ := d
    change a/2=p*k at hk
    have ko := (Nat.odd_mul.mp (hk ▸ odd)).2
    rw [hk,pow_mul]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (4^p) 1
  have born (r : ℕ) (pr : r.Prime) (r2 : r≠2) (r5 : r≠5) (div : r∣4^p+1) : r∈F :=
    (belongs pf b.partition.left pr r2 r5).mp ((div.trans big).mul_right _)
  have seven (r : ℕ) (hr : r∈F) (sev : 7∣r+1) : False :=
    abs7 ((belongs pf b.partition.left (by decide : Nat.Prime 7) (by decide) (by decide)).mp
      ((sev.trans (Finset.dvd_prod_of_mem (fun q => q+1) hr)).mul_left _))
  have table : ∀ i : Fin 23, i.val.Prime → i.val∈([2,3,5,7,11,13,17,19]:List ℕ) := by decide +kernel
  have ss : p∈([2,3,5,7,11,13,17,19]:List ℕ) := table ⟨p,bad⟩ hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ss
  rcases ss with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 2∣a/2 at d;omega
  · exact abs13 (born 13 (by decide) (by decide) (by decide) (by decide))
  · exact seven 41 (born 41 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · have eq := uniq 3 (by decide) (by decide) (by decide) 29
      (sub (born 29 (by decide) (by decide) (by decide) (by decide))) 113
      (sub (born 113 (by decide) (by decide) (by decide) (by decide))) (by decide) (by decide)
    omega
  · exact seven 2113 (born 2113 (by decide +kernel) (by decide) (by decide) (by decide)) (by decide)
  · exact sqSucc 3 (by decide) (by decide) (by decide) 53
      (sub (born 53 (by decide) (by decide) (by decide) (by decide))) (by decide)
  · have eq := uniq 3 (by decide) (by decide) (by decide) 137
      (sub (born 137 (by decide) (by decide) (by decide) (by decide))) 953
      (sub (born 953 (by decide +kernel) (by decide) (by decide) (by decide))) (by decide) (by decide)
    omega
  · exact exclusive 229 (by decide +kernel) (by decide) (by decide) ((show 229∣4^19+1 by decide).trans big) 457
      (sub (born 457 (by decide +kernel) (by decide) (by decide) (by decide))) (by decide)

theorem distinct_index_five_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) :
    let N := (padicValNat 2 n/2).primeFactors.card
    26*N+1 ≤ n.factorization 5 ∧ 34*N ≤ n.factorization 5+7 := by
  obtain ⟨F,G,b⟩ := of_unitaryPerfect hn hs el he
  have gap : ∀ p∈(padicValNat 2 n/2).primeFactors, 23≤p := fun p h =>
    small_index_excluded hn hs el he b (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  have all := large_index_five_exponent hn hs el he
  simpa only [Finset.filter_true_of_mem gap] using all

end LocalizedFloor



namespace OMA.ChargeSlope

def base : ℚ := 128/125

def normalized (i m t : ℕ) : ℚ := (2:ℚ)^i * 5^t / 2^m

private theorem discrete_value (i m t : ℕ) :
    base^t * (normalized i m t)^3 = (2:ℚ)^(3*i+7*t) / 2^(3*m) := by
  have five : ((5:ℚ)^t)^3 = (125:ℚ)^t := by
    rw [←pow_mul, Nat.mul_comm t 3, pow_mul]; norm_num
  have two (x : ℕ) : ((2:ℚ)^x)^3 = (2:ℚ)^(3*x) := by rw [←pow_mul, Nat.mul_comm]
  have b : base^t * 125^t = (2:ℚ)^(7*t) := by
    rw [←mul_pow, pow_mul]; norm_num [base]
  dsimp only [normalized]
  rw [div_pow, mul_pow, five, two, two, pow_add, ←b]
  ring

private theorem next_power {i m t b : ℕ}
    (h : (2:ℚ)^b < base^t * (normalized i m t)^3) :
    (2:ℚ)^(b+1) ≤ base^t * (normalized i m t)^3 := by
  rw [discrete_value] at h ⊢
  have far : b+3*m < 3*i+7*t := by
    by_contra! near
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) near
    rw [pow_add (2:ℚ) b (3*m)] at hpow
    exact (not_le_of_gt ((lt_div_iff₀ (by positivity)).mp h)) hpow
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem half_gap {i m t : ℕ} (pos : 0 < t) (low : 511/512 ≤ normalized i m t) :
    2 ≤ base^t * (normalized i m t)^3 := by
  have bt : base ≤ base^t := by simpa using
    (pow_le_pow_right₀ (by norm_num [base] : 1 ≤ base) (show 1 ≤ t by omega))
  have cu := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 511/512) low 3
  have weight := mul_le_mul bt cu (by norm_num) (by dsimp [base]; positivity)
  apply next_power (b:=0)
  norm_num [base] at weight ⊢
  linarith

theorem three_gap {i m t : ℕ} (pos : 0 < t)
    (low : (4/3)*(511/512) ≤ normalized i m t) :
    4 ≤ base^t * (normalized i m t)^3 := by
  have bt : base ≤ base^t := by simpa using
    (pow_le_pow_right₀ (by norm_num [base] : 1 ≤ base) (show 1 ≤ t by omega))
  have cu := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ (4/3)*(511/512)) low 3
  have weight := mul_le_mul bt cu (by norm_num) (by dsimp [base]; positivity)
  apply next_power (b:=1)
  norm_num [base] at weight ⊢
  linarith

/-- Combine the two half bounds. Use b=0 usually and b=1 when the half contains 3. -/
theorem pair_gap {i j m t u b : ℕ}
    (h : 2*2^b ≤ base^t*(normalized i m t)^3)
    (h' : 2 ≤ base^u*(normalized j m u)^3) :
    4*2^b ≤ base^(t+u)*(normalized i m t*normalized j m u)^3 := by
  have hm := mul_le_mul h h' (by norm_num) (by
    have hb : (0:ℚ) < base := by norm_num [base]
    dsimp [normalized]; positivity)
  rw [pow_add,mul_pow]
  nlinarith only [hm]

theorem accumulate {ι : Type*} (S : Finset ι) (t r : ι → ℕ) (V : ι → ℚ)
    (h : ∀ x ∈ S, 4 * 2^(r x) ≤ base^(t x)*(V x)^3) :
    (4:ℚ)^S.card * 2^(∑ x ∈ S,r x) ≤ base^(∑ x ∈ S,t x) * (∏ x ∈ S,V x)^3 := by
  have hi := Finset.prod_le_prod (s:=S) (fun x _ => (by positivity : 0 ≤ (4:ℚ)*2^(r x))) h
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow] using hi

end OMA.ChargeSlope

namespace OMA.ChargeRounding

abbrev base : ℚ := 128/125
abbrev slack : ℚ := 1+1/1048576

private theorem rounded {N s a : ℕ} {K C : ℚ} (hK : 0 < K)
    (hC : C < K*base^(a+1))
    (bound : K*4^N ≤ base^(s+N)*C*slack^(3*N)) : 57*N ≤ s+a := by
  have four : base^58*slack^3 ≤ 4 := by norm_num [base, slack]
  have scaled := pow_le_pow_left₀ (by norm_num [base,slack] : 0 ≤ base^58*slack^3) four N
  rw [mul_pow, ← pow_mul, ← pow_mul] at scaled
  have lower := mul_le_mul_of_nonneg_left scaled hK.le
  have outer := lower.trans bound
  have hT : 0 < slack^(3*N) := by positivity
  have cancelled : K*base^(58*N) ≤ base^(s+N)*C := by
    rw [← mul_assoc] at outer
    exact le_of_mul_le_mul_right outer hT
  by_contra! bad
  have ex : s+N+(a+1) ≤ 58*N := by omega
  have power := pow_le_pow_right₀ (by norm_num [base] : (1:ℚ) ≤ base) ex
  have comp := mul_le_mul_of_nonneg_left power hK.le
  have strict := mul_lt_mul_of_pos_left hC (show 0 < base^(s+N) by positivity)
  rw [pow_add] at comp
  linarith only [comp,strict,cancelled]

theorem clean_charge_bound {N s : ℕ}
    (h : (4:ℚ)^N ≤ base^(s+N)*(39/32)^3*slack^(3*N)) :
    57*N ≤ s+25 := by
  apply rounded (K:=1) (C:=(39/32)^3) (by norm_num)
  · norm_num [base]
  · simpa using h

theorem marked_charge_bound {N s : ℕ}
    (h : (2:ℚ)*4^N ≤ base^(s+N)*(13/8)^3*slack^(3*N)) :
    57*N ≤ s+32 := by
  apply rounded (K:=2) (C:=(13/8)^3) (by norm_num)
  · norm_num [base]
  · exact h

end OMA.ChargeRounding

namespace OMA.ChargeSlope

open TwoSeed AurifPure

theorem normalized_eq_mass {h i t : ℕ} {S : Finset ℕ} (side : Bool)
    (ps : ∀ p ∈ S, 0 < p) (E : half h side * up S = 2^i * 5^t * down S) :
    normalized i (2*h+1) t = (half h side : ℚ) / 2^(2*h+1) * mass S := by
  have dn : (0:ℚ) < down S := by exact_mod_cast pos_down ps
  have ev : (half h side : ℚ) * mass S = (2:ℚ)^i * 5^t := by
    rw [mass_eq ps]
    field_simp
    exact_mod_cast (show half h side * up S = down S * 2^i * 5^t by rw [E]; ring)
  rw [normalized, ← ev]
  ring

theorem single_half_ratio_lower {h : ℕ} (large : 10 ≤ h) (side : Bool) :
    511/512 ≤ (half h side : ℚ)/2^(2*h+1) := by
  have lo : (511:ℚ)*2^(2*h+1) ≤ 512*(half h side : ℚ) := by
    exact_mod_cast (LocalizedFloor.band large side).1
  apply (le_div_iff₀ (by positivity)).2
  linarith

theorem pair_half_ratio_bound {h : ℕ} (large : 10 ≤ h) :
    ((half h false : ℚ)/2^(2*h+1))*((half h true : ℚ)/2^(2*h+1)) ≤ 1+1/1048576 := by
  let q := 2*h+1
  have halves : (half h false : ℚ)*(half h true : ℚ) = (4:ℚ)^q + 1 := by
    exact_mod_cast half_product h
  have den : (2:ℚ)^q*2^q = 4^q := by rw [← mul_pow]; norm_num
  have lg : (4:ℚ)^10 ≤ 4^q :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [q]; omega)
  change ((half h false : ℚ)/2^q)*((half h true : ℚ)/2^q) ≤ _
  rw [div_mul_div_comm, halves, den]
  apply (div_le_iff₀ (by positivity)).2
  norm_num at lg
  linarith

end OMA.ChargeSlope

namespace OMA.ChargeSlope
open TwoSeed AurifPure

theorem forest_pair_gap {F : Finset ℕ} {h i t : ℕ} (large : 10 ≤ h)
    (ps : ∀ p ∈ F, p.Prime ∧ p ≠ 2) (cap : mass F ≤ 13/8)
    (E : AurifPure.primitivePart (2*h+1) * up F = 2^i * 5^t * down F) :
    4 * (if 3 ∈ F then 2 else 1) ≤
      base^(t+1) * (((1:ℚ)+1/1048576)*mass F)^3 := by
  have eq := AurifPure.part_eq (p := 2*h+1) (show Odd (2*h+1) from ⟨h,rfl⟩)
  have restored : half h false * half h true * up F = 2^i * 5^(t+1) * down F := by
    rw [half_product,←eq,pow_succ]
    calc
      _ = 5 * (AurifPure.primitivePart (2*h+1) * up F) := by ring
      _ = _ := by rw [E]; ring
  obtain ⟨C,D,X,Y,dis,un,ec,ed,xy⟩ := split F ps _ _ _ restored
  obtain ⟨ic,tc,rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X∣2^i*5^(t+1))
  obtain ⟨id,td,rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^ic*5^tc) : Y∣2^i*5^(t+1))
  have vs := congrArg (fun x : ℕ => x.factorization 5) xy
  simp only [Nat.factorization_mul (by positivity : 2^ic*5^tc≠0) (by positivity : 2^id*5^td≠0),
    Finsupp.add_apply,v5] at vs
  have fc : C⊆F := un ▸ Finset.subset_union_left
  have fd : D⊆F := un ▸ Finset.subset_union_right
  have one (S : Finset ℕ) : 1 ≤ mass S := by simpa [mass] using submass (Finset.empty_subset S)
  have sides (S : Finset ℕ) (sf : S ⊆ F) (b : Bool) {j u : ℕ}
      (eb : half h b * up S = 2^j * 5^u * down S) :
      2 ≤ base^u*(normalized j (2*h+1) u)^3 ∧
      (3 ∈ S → 4 ≤ base^u*(normalized j (2*h+1) u)^3) := by
    have pp (p : ℕ) (hp : p ∈ S) := ps p (sf hp)
    have upos : 0 < u := by
      by_contra! bad
      have zero : u=0 := by omega
      exact pure_half_impossible large pp ((submass sf).trans cap) b (by simpa [zero] using eb)
    have low : 511/512*mass S ≤ normalized j (2*h+1) u := by
      rw [normalized_eq_mass b (fun p hp => (pp p hp).1.pos) eb]
      exact mul_le_mul_of_nonneg_right (single_half_ratio_lower large b) (by linarith [one S])
    constructor
    · exact half_gap upos (by linarith only [low, one S])
    · intro h3
      have wm : (4:ℚ)/3 ≤ mass S := by
        have g := submass (Finset.singleton_subset_iff.mpr h3)
        norm_num [mass,wt] at g ⊢
        exact g
      apply three_gap upos
      linarith only [wm,low]
  have c := sides C fc false ec
  have d := sides D fd true ed
  have pair : 4*(if 3 ∈ F then 2 else 1) ≤
      base^(tc+td)*(normalized ic (2*h+1) tc * normalized id (2*h+1) td)^3 := by
    by_cases marked : 3 ∈ F
    · rw [if_pos marked]
      rw [←un] at marked
      rcases Finset.mem_union.mp marked with mc | md
      · exact pair_gap (b:=1) (by norm_num; exact c.2 mc) d.1
      · simpa [add_comm, mul_comm] using
          (pair_gap (b:=1) (by norm_num; exact d.2 md) c.1)
    · rw [if_neg marked]
      exact pair_gap (b:=0) (by simpa using c.1) d.1
  have fg : mass C*mass D=mass F := by rw [←un]; exact (Finset.prod_union dis).symm
  have ratios := pair_half_ratio_bound large
  have prodNorm : normalized ic (2*h+1) tc * normalized id (2*h+1) td ≤
      ((1:ℚ)+1/1048576)*mass F := by
    rw [normalized_eq_mass false (fun p hp => (ps p (fc hp)).1.pos) ec,
        normalized_eq_mass true (fun p hp => (ps p (fd hp)).1.pos) ed]
    calc
      _ = ((half h false : ℚ)/2^(2*h+1) * ((half h true : ℚ)/2^(2*h+1))) *
          (mass C * mass D) := by ring
      _ ≤ _ := by rw [fg]; exact mul_le_mul_of_nonneg_right ratios (by linarith [one F])
  have bb : (0:ℚ) ≤ base^(t+1) := by dsimp [base]; positivity
  have np : 0 ≤ normalized ic (2*h+1) tc * normalized id (2*h+1) td := by
    dsimp [normalized]; positivity
  rw [show tc+td=t+1 by omega] at pair
  exact pair.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np prodNorm 3) bb)

end OMA.ChargeSlope

namespace OMA.ChargePacking
open TwoSeed AurifPure
open OMA.ChargeRounding (base slack)

def mark (F : Finset ℕ) : ℚ := if 3 ∈ F then 2 else 1

private theorem mark_pos (F : Finset ℕ) : 0 ≤ mark F := by unfold mark; split <;> norm_num

private theorem mark_union {A B F : Finset ℕ} (d : Disjoint A B) (u : A ∪ B = F) :
    mark F = mark A * mark B := by
  subst F
  by_cases ha : 3 ∈ A
  · have hb := Finset.disjoint_left.mp d ha
    simp [mark,ha,hb]
  · simp [mark,ha]

/-- Split off the primitive parts one at a time and multiply their charge bounds. -/
theorem pack (L : List ℕ) {R a s : ℕ} {F : Finset ℕ}
    (ps : ∀ p ∈ F, p.Prime ∧ p ≠ 2) (D : L.prod ∣ R) (E : R*up F=2^a*5^s*down F)
    (cost : ∀ d ∈ L, ∀ T ⊆ F, ∀ i t : ℕ, d*up T=2^i*5^t*down T →
      4*mark T ≤ base^(t+1)*(slack*mass T)^3) :
    mark F * 4^L.length ≤ base^(s+L.length)*(mass F)^3*slack^(3*L.length) := by
  classical
  induction L generalizing R a s F with
  | nil =>
    have lower := submass (Finset.empty_subset F)
    have unit : 1 ≤ mass F := by simpa [mass] using lower
    have wb : mark F ≤ (mass F)^3 := by
      by_cases h : 3 ∈ F
      · have wt := submass (Finset.singleton_subset_iff.mpr h)
        rw [show mass ({3} : Finset ℕ) = 4/3 by norm_num [mass,TwoSeed.wt]] at wt
        have cube := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 4/3) wt 3
        simp only [mark,if_pos h]
        norm_num at cube; linarith
      · simpa [mark,h] using (one_le_pow₀ unit : 1 ≤ (mass F)^3)
    simpa using wb.trans (le_mul_of_one_le_left (by positivity : 0 ≤ mass F^3)
      (one_le_pow₀ (by norm_num [base] : 1 ≤ base) : 1 ≤ base^s))
  | cons d L ih =>
    obtain ⟨v,hv⟩ := D
    have ed : d*(L.prod*v)*up F=2^a*5^s*down F := by
      simpa only [hv,List.prod_cons,Nat.mul_assoc] using E
    obtain ⟨A,B,X,Y,dis,cover,ex,ey,xy⟩ := split F ps d (L.prod*v) (2^a*5^s) ed
    obtain ⟨i,j,rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X ∣ 2^a*5^s)
    obtain ⟨u,w,rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^i*5^j) : Y ∣ 2^a*5^s)
    have eq : 2^(i+u)*5^(j+w)=2^a*5^s := by simpa [pow_add,mul_mul_mul_comm] using xy
    have ve := congrArg (fun n : ℕ => n.factorization 5) eq
    simp only [v5] at ve
    have sa : A ⊆ F := cover ▸ Finset.subset_union_left
    have sb : B ⊆ F := cover ▸ Finset.subset_union_right
    have capA := cost d (by simp) A sa i j ex
    have capB := ih (fun r hr => ps r (sb hr)) (dvd_mul_right L.prod v) ey
      (fun t ht S sub v w ee => cost t (by simp [ht]) S (sub.trans sb) v w ee)
    have massA : 1 ≤ mass A := by simpa [mass] using submass (Finset.empty_subset A)
    have mult := mul_le_mul capA capB
      (mul_nonneg (mark_pos B) (by positivity)) (by dsimp [slack,base]; positivity)
    have mf : mass F=mass A*mass B := by rw [←cover]; exact Finset.prod_union dis
    rw [List.length_cons, mark_union dis cover, mf,
      show s+(L.length+1)=(j+1)+(w+L.length) by omega, pow_add base,
      show 3*(L.length+1)=3+3*L.length by omega, pow_add slack, pow_succ (4:ℚ)]
    simp only [mul_pow] at mult ⊢
    linarith only [mult]

end OMA.ChargePacking

namespace OMA.ChargePacking
open TwoSeed AurifPure

/-- Each prime index gives a pair of primitive factors. Their total contribution
uses the one finite mass budget of the forest. -/
theorem large_index_slope {F H : Finset ℕ} {k i s : ℕ}
    (ko : Odd k) (ps : ∀ p ∈ F,p.Prime ∧ p ≠ 2)
    (cap : mass F ≤ 13/8) (absence : ∀ T ⊆ F, 3 ∉ T → mass T ≤ 39/32)
    (E : (4^k+1)*up F=2^i*5^(s+1)*down F)
    (good : ∀ p ∈ H, p.Prime ∧ 23 ≤ p ∧ p ∣ k) :
    57*H.card ≤ s+(if 3 ∈ F then 32 else 25) := by
  classical
  have ko2 := Nat.odd_iff.mp ko
  have parts (p : ℕ) (hp : p ∈ H) : AurifPure.primitivePart p ∣ 4^k+1 := by
    obtain ⟨pr,lg,d⟩ := good p hp
    have po := pr.odd_of_ne_two (by omega)
    have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z:=4) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_odd d ko2)
    apply (show AurifPure.primitivePart p ∣ 4^p+1 by rw [←AurifPure.part_eq po];exact dvd_mul_right _ _).trans
    simpa only [Nat.add_comm] using lift
  have dv := Finset.prod_dvd_of_isRelPrime (t:=H) (s:=AurifPure.primitivePart)
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
      (AurifPure.parts_coprime (good p hp).1 (good q hq).1 (good p hp).2.1 (good q hq).2.1 ne)) parts
  have no : Nat.Coprime 5 (∏p∈H,AurifPure.primitivePart p) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => Nat.prime_five.coprime_iff_not_dvd.mpr (AurifPure.no_five_part (good p hp).1 (good p hp).2.1))
  have five := show 5 ∣ 4^k+1 by simpa using ko.nat_add_dvd_pow_add_pow (x:=4) (y:=1)
  obtain ⟨U,hU⟩ := five
  have uv := no.mul_dvd_of_dvd_of_dvd (show 5 ∣ 4^k+1 from ⟨U,hU⟩) dv
  rw [hU] at uv E
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) uv
  have eq : U*up F=2^i*5^s*down F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using E
  let L := H.toList.map AurifPure.primitivePart
  have dp : L.prod ∣ U := by simpa [L,Finset.prod_map_toList] using div
  have ans := pack L ps dp eq (fun x hx T sub b t et => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pp,pl,_⟩ := good p (Finset.mem_toList.mp hp)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have ident : 2*(p/2)+1=p := by omega
    apply OMA.ChargeSlope.forest_pair_gap (h:=p/2) (i:=b) (by omega)
      (fun q hq => ps q (sub hq)) ((submass sub).trans cap)
    simpa only [ident] using et)
  have len : L.length = H.card := by simp [L]
  rw [len] at ans
  by_cases h : 3 ∈ F
  · simp only [if_pos h]
    apply OMA.ChargeRounding.marked_charge_bound
    have massF : 0 ≤ mass F := by
      have t := submass (Finset.empty_subset F)
      have : 1 ≤ mass F := by simpa [mass] using t
      linarith
    have cap3 := pow_le_pow_left₀ massF cap 3
    simp only [mark,if_pos h] at ans
    exact ans.trans (by gcongr)
  · simp only [if_neg h]
    apply OMA.ChargeRounding.clean_charge_bound
    have massF : 0 ≤ mass F := by
      have t := submass (Finset.empty_subset F)
      have : 1 ≤ mass F := by simpa [mass] using t
      linarith
    have b := absence F (by rfl) h
    have cap3 := pow_le_pow_left₀ massF b 3
    simp only [mark,if_neg h,one_mul] at ans
    exact ans.trans (by gcongr)

end OMA.ChargePacking

namespace OMA.ChargePacking
open TwoSeed AurifPure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem actual_index_slope {n : ℕ} {F G : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) (b : Budget n F G) :
    let N := ((padicValNat 2 n/2).primeFactors.filter (fun p => 23 ≤ p)).card
    57*N ≤ units 5 F+(if 3∈F then 32 else 25) := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 5
  let H := (a/2).primeFactors.filter (fun p => 23 ≤ p)
  change 57*H.card ≤ units 5 F+(if 3∈F then 32 else 25)
  obtain ⟨ps,no5,E⟩ := setup hn hs
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have good (p : ℕ) (hp : p∈H) : p.Prime ∧ 23≤p ∧ p∣a/2 := by
    obtain ⟨prime,lg⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors prime,lg,Nat.dvd_of_mem_primeFactors prime⟩
  by_cases hsmall : H=∅
  · simp [hsmall]
  have ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr hsmall
  obtain ⟨_,lr,dr⟩ := good r hr
  have la := Nat.le_of_dvd (by omega : 0<a/2) dr
  obtain ⟨q,qP,dq,_⟩ := EvenMarkedThirteen.small_three ps E (show 10≤a by omega) (by omega) he
  obtain ⟨child,_,_,_,_,_,_,_⟩ := facts ps (hK5 e) E
  have pm := child 3 (by decide) (by decide) (by decide) q qP dq
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (hm : p∈F) := ps p (sub hm)
  obtain ⟨u,j,eq⟩ := b.partition.left
  have v := value (fun q hq => ⟨(PF q hq).1,fun (z:q=5) => no5 (sub (z ▸ hq))⟩)
    (by decide : Nat.Prime 5) (by positivity) (by positivity : 0<2^u*5^j) eq
  rw [v5,(seed_units ps E ha he).1] at v
  have base : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  apply large_index_slope (i := u) (Nat.odd_iff.mpr (by omega : (a/2)%2=1)) PF (binary_cap ps b.partition he)
    (fun T tf nt => LocalizedFloor.without_three_cap ps b.partition he pm tf nt) _ good
  rw [base,show units 5 F+1=j by omega];exact eq


theorem five_exponent_slope {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) :
    let N := ((padicValNat 2 n/2).primeFactors.filter (fun p => 23 ≤ p)).card
    57*N ≤ n.factorization 5+31 := by
  obtain ⟨F,G,b⟩ := of_unitaryPerfect hn hs el he
  have bound := actual_index_slope hn hs el he b
  have sum := b.five_total
  by_cases h : 3 ∈ F
  · simp only [if_pos h] at bound
    dsimp only; omega
  · simp only [if_neg h] at bound
    dsimp only; omega

theorem distinct_index_slope {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) :
    57*(padicValNat 2 n/2).primeFactors.card ≤ n.factorization 5+31 := by
  obtain ⟨F,G,b⟩ := of_unitaryPerfect hn hs el he
  have gap : ∀ p∈(padicValNat 2 n/2).primeFactors, 23≤p := fun p h =>
    LocalizedFloor.small_index_excluded hn hs el he b (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)
  simpa only [Finset.filter_true_of_mem gap] using five_exponent_slope hn hs el he

end OMA.ChargePacking
