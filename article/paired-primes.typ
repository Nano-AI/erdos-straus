// Build from the project root with
// typst compile article/paired-primes.typ output/pdf/paired-primes.pdf
// Supply --input author="Name" to add a byline and PDF author metadata.
#let byline = sys.inputs.at("author", default: "")
#let paper-title = "Delayed Type II solutions and disjoint pairs in the Erdős–Straus equation"
#let ink = rgb("#18272e")
#let deep = rgb("#113b41")
#let teal = rgb("#076862")
#let slate = rgb("#485d61")
#let rule = rgb("#afc5c4")
#let light = rgb("#f1f7f6")
#set document(title: paper-title, author: if byline == "" { () } else { (byline,) },
  description: "For any fixed bounds, a reduced residue class forces many disjoint solutions and excludes all small Type II indices.", date: none)
#set page(paper: "us-letter", margin: (x: 69pt, top: 66pt, bottom: 63pt),
  header-ascent: 13pt, footer-descent: 14pt,
  header: context [
    #set text(size: 9pt, fill: slate)
    #if counter(page).get().first() == 1 {
      text(tracking: 1pt, fill: teal, weight: "bold")[NUMBER THEORY]
      h(1fr)
      [Research note #h(3pt) · #h(3pt) 14 December 2026]
    } else {
      [#emph[Delayed Type II solutions and disjoint pairs]]
      h(1fr)
      [Erdős–Straus equation]
    }
    #v(3pt)
    #line(length: 100%, stroke: 0.5pt + rule)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.5pt + rule)
    #v(3pt)
    #text(size: 9pt, fill: slate)[Working draft #h(3pt) · #h(3pt) Lean 4.36.0]
    #h(1fr)
    #text(size: 9.5pt, weight: "bold", fill: deep)[#counter(page).display("1") #h(2pt) / #h(2pt) #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.8pt, fill: ink, lang: "en", number-type: "lining")
#set par(justify: true, leading: 0.68em, spacing: 0.94em)
#set block(spacing: 0.74em)
#show math.equation: set text(font: "New Computer Modern Math", size: 0.94em)
#show math.equation.where(block: true): set block(above: 0.84em, below: 0.84em)
#show link: set text(fill: teal)
#show heading: it => block(above: 1.35em, below: 0.8em, sticky: true)[
  #text(font: "Libertinus Serif", size: 15.5pt, weight: "bold", fill: deep, it.body)
]
#let sec(n, name) = heading(level: 1)[#text(fill: teal)[#n.] #h(2pt)#name]
#let lead(body) = text(fill: deep, weight: "bold", body)
#let proof = emph[Proof.]
#let qed = box(width: 6pt, height: 6pt, stroke: 0.65pt + teal)
#let code(n) = box(text(font: "DejaVu Sans Mono", size: 0.81em, fill: deep, n))
#let ref(n) = text(fill: teal)[\[#n\]]
#let modn(n) = $space ("mod" #n)$
#let stmt(body) = block(width: 100%, fill: light, stroke: (left: 1.6pt + teal), inset: (x: 13pt, y: 10pt), breakable: false, body)
#let maths = "https://arxiv.org/pdf/1107.1010"
#let dahan = "https://arxiv.org/pdf/2611.08717"
#let tryb = "https://arxiv.org/pdf/2611.14167v2"
#let pnt = "https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2"

#block(below: 12pt)[
  #set par(justify: false, leading: 9pt)
  #text(size: 22.4pt, weight: "bold", fill: deep)[Delayed Type II solutions and disjoint pairs \ in the Erdős–Straus equation]
  #if byline != "" { v(7pt); text(size: 12pt, style: "italic", byline) }
]
#block(inset: (x: 9pt), above: 0pt, below: 12pt)[
  #set text(size: 11.2pt)
  #lead[Abstract.] Can $4/p$ have many representations as a sum of three unit fractions while every representation with two multiples of $p$ requires both multiples to be large? For any fixed $B$ and $K$, we construct a reduced residue class in which every sufficiently large prime has $K$ pairs of solutions with $6K$ distinct denominators. Yet in every solution with two multiples of $p$, both multiples exceed $B p$. A divisor of $3p+2$ supplies one solution of each type. The Chinese remainder theorem lets us prescribe many such divisors. We formalize the progression and infinitude statements in Lean 4.
]

#sec(1, [The question and the result])
The Erdős–Straus conjecture asks whether every integer $n >= 2$ has a representation
$ 4/n = 1/x + 1/y + 1/z, quad x,y,z in ZZ_(>0). $
It suffices to treat primes, since multiplying the denominators by $m$ takes a solution for $p$ to one for $m p$. For prime $p$, clearing denominators shows that $p$ divides at least one of them. If it divided all three, the sum would be at most $3/p$. We follow Elsholtz and Tao #ref(1) and call the two possibilities *Type I* and *Type II*, according as exactly one or exactly two denominators are multiples of $p$.

Write a Type II triple as $(x,p t,p u)$, with $x,t,u$ positive integers. A natural search for this type tries $t=1,2,3,dots$ in order. Does a large supply of solutions force this search to succeed early?

#stmt[
  #lead[Theorem 1.] Let $B,K$ be positive integers. There are integers $a,M,C$ with $M>0$ and $gcd(a,M)=1$ such that every prime $p>C$ with $p equiv a #modn($M$)$ is $1$ modulo $840$ and satisfies both properties below.

  #set enum(indent: 1pt, body-indent: 5pt, spacing: 6pt)
  + Every Type II representation $(x,p t,p u)$ has $t>B$ and $u>B$. This holds without ordering the terms or requiring distinct denominators.
  + There are $K$ pairs of representations, one of each type per pair. All $6K$ denominators are distinct. In each pair, order the two triples as $(X,Y,Z)$ of Type I and $(x,y,z)$ of Type II. Then
    $ X<x<y<Y<z<Z, quad y=p t, quad 4X=p+4t-1. $

  In particular, infinitely many primes have these properties.
]

For example, we can exclude the first billion indices and still require a million solutions that use three million different denominators. The theorem proves existence for this choice without locating any particular prime.

Elsholtz and Tao #ref(1) give lower bounds for representation counts. Dahan #ref(2) gives lower bounds for Type II witness sizes on a sequence of primes. We prescribe a delay and a number of disjoint pairs on the same progression. Its modulus depends on both parameters. This leaves existence for an arbitrary prime open.

#pagebreak()
#sec(2, [Excluding the first indices])
For $t>=1$ put $q=4t-1$. Say that $t$ admits a *split* if some positive integer $D$ satisfies the two divisibility conditions
$ D divides t^2, quad q divides p+4D. $

#lead[Lemma 2.] If $p$ is prime, $4t<=p$ and $(x,p t,p u)$ represents $4/p$, then $t$ admits a split. If $p equiv 1 #modn($q$)$, no split at $t$ is possible.

#proof Clearing denominators and dividing by $p^2$ gives
$ 4 x t u = p t u + x(t+u). $
We have $x<p$ since otherwise the three reciprocals sum to at most $3/p$. Set $D=q x-p t$. The preceding identity yields
$ D u = x t, quad D(q u-t)=p t^2. $
Thus $D>0$. Further, $D equiv q x #modn($p$)$ is nonzero modulo $p$, since $0<q,x<p$. Therefore $D divides t^2$. Finally $p+4D=q(4x-p)$, as required.

Now suppose a split exists and put $m=t^2/D$. Multiplying $p+4D$ by $4m$ and using $16t^2 equiv 1 #modn($q$)$ gives $q divides 4p m+1$. One of $D,m$ is at most $t$. If $p equiv 1 #modn($q$)$, the smaller factor $r$ satisfies #box[$q divides 4r+1$]. Since $0<4r+1<2q$, this would give $4r+1=4t-1$, impossible modulo $4$. #qed

#lead[Conversely,] a split constructs a representation. For $m=t^2/D$ take
$ x=(p t+D)/q, quad u=(p m+t)/q. $
Both quotients are integral by multiplying $p+4D$ by $t$ and by $m$, respectively, and using #box[$4t equiv 1 #modn($q$)$]. Now $D u=x t$, which recovers the equation above. The obstruction in Lemma 2 applies to either multiple by symmetry.

#sec(3, [One divisor supplies two representations])
Assume $p equiv 1 #modn($24$)$ is prime. Set $n=3p+2$ and choose a divisor $q$ of $n$ with $q equiv 23 #modn($24$)$ and $q<p$. Define positive integers
$ b=n/q, quad d=(q+1)/24, quad e=(p+q)/24, quad t=6d. $
The following two triples use the same $q$.
$ "Type II" quad (x,y,z) &= (2b d, 6p d, 3p b d), \
  "Type I" quad (X,Y,Z) &= (6e, 2b e, 3p b e). $
The first formula specializes the Type II identity in #ref(3), Lemma 2.1. The second uses the same cofactor $b$ and replaces $d$ by $e=d+(p-1)/24$. Multiplying the two unit fraction equations by $6p b d$ and $6p b e$, respectively, reduces them to
$ 24b d=n+b, quad 24b e=n+p b. $
Both follow from $q b=n$. As $0<q<p$, the identities $q b=3p+2$, $24d=q+1$ and $24e=p+q$ show that $p$ divides none of $b,d,e$. Indeed $q+1$ is even, so it cannot equal the odd prime $p$. Thus the types are as claimed, with $y=p t$ and $4X=p+q=p+4t-1$.

#pagebreak()
#sec(4, [Separating all six denominators])
#lead[Lemma 3.] Suppose $p>4Q^2$. For each divisor $q<=Q$ as in §3, the six entries satisfy
$ X < x < y < Y < z < Z. $
The six ranges remain disjoint across different choices of $q$. Within any one position distinct choices give distinct values.

#proof Since $23 <= q <= Q$ and $b=(3p+2)/q$, we have $12Q < b < p$. Multiplication by $24$ clears all divisions. With $q b=n$ the six expressions, in the proposed order, are
#align(center)[
#table(columns: (auto,auto,auto), inset: (x: 14pt, y: 5pt), stroke: none,
  table.hline(stroke: 0.6pt + rule),
  $24X=6(p+q)$, $24x=2(n+b)$, $24y=6p(q+1)$,
  $24Y=2(n+p b)$, $24z=3p(n+b)$, $24Z=3p(n+p b)$,
  table.hline(stroke: 0.6pt + rule))
]
For any choices, $3q<b$ gives $X<x$, and $x<p<=y$. We have $y<Y$ since #box[$3(q+1)<b$]. Next,
$ 24Y < 2(n+p^2) < 3p n < 24z. $
Finally, for any two cofactors $b,b'$ we have $b<p b'$, giving $z<Z$. Each entry increases strictly with either $q$ or $b$, and $b$ decreases strictly as $q$ increases. This proves both assertions. #qed

#sec(5, [Constructing the progression])
#lead[Proof of Theorem 1.] Put
$ L=(4B+840)!, quad R=24L-1, quad Q=R^(2K+1). $
Impose the two congruences
$ p equiv 1 #modn($L$), quad p equiv (Q-2)/3 #modn($Q$). $
Since $Q equiv 23 #modn($24$)$, the second residue is integral and coprime to $Q$. Indeed a common divisor would divide $2$, and $Q$ is odd. Also $gcd(L,Q)=1$. The Chinese remainder theorem gives a single reduced class modulo $M=L Q$.

Take a prime $p>C=max(4B,4Q^3)$ in this class. Then $p$ is $1$ modulo $840$. Each #box[$1<=t<=B$] has $4t-1$ dividing $L$, so Lemma 2 excludes such $t$ in every Type II triple.

The second congruence gives $Q divides 3p+2$. Each of the $K$ divisors
$ q_i = R^(2i+1), quad 0 <= i < K, $
is $23$ modulo $24$. Section 3 gives a pair at each $t_i=(q_i+1)/4$. Lemma 3 gives $6K$ distinct denominators. By Dirichlet’s theorem, the class contains infinitely many primes. #qed

#lead[Density for fixed parameters.] Of the $pi(H)$ primes up to $H$, let $A(H)$ count those satisfying both properties. The prime number theorem for progressions #ref(4) gives
$ liminf_(H -> infinity) A(H)/pi(H) >= 1/phi(M)>0. $
Here $phi$ is Euler’s totient. This bound depends on $B,K$ and is outside the Lean verification.

#pagebreak()
#sec(6, [A worked example])
Take $p=68 thin 041=81 dot 840+1$. The first five indices fail the split test. For a quick check use the smaller factor $r divides t^2$ from Lemma 2. The table lists residues in the same order as the candidates $r$. Neither of the final columns contains zero.
#let tab(head, values, widths) = block(width: 100%, above: 9pt, below: 10pt)[
  #set text(size: 10.5pt, number-width: "tabular")
  #table(columns: widths, align: center,
    inset: (x: 4pt,y: 4.7pt), fill: (x,y) => if y == 0 { light },
    stroke: none, table.hline(stroke: 0.6pt + teal),
    table.header(..head), table.hline(stroke: 0.4pt + rule),
    ..values, table.hline(stroke: 0.6pt + teal))
]
#tab(($t$,$q=4t-1$,[$r$],[$p+4r$ mod $q$],[$4p r+1$ mod $q$]),(
  [1], [3], [1], [2], [2],
  [2], [7], [1, 2], [5, 2], [5, 2],
  [3], [11],[1, 3], [10, 7], [3, 7],
  [4], [15],[1, 2, 4], [5, 9, 2], [5, 9, 2],
  [5], [19],[1, 5], [6, 3], [9, 3],
), (0.45fr, 1fr, 1fr, 1.4fr, 1.45fr))

Here $3p+2=204 thin 125=23 dot 8 thin 875=71 dot 2 thin 875$. Both $23$ and $71$ are $23$ modulo $24$, and $p>4 dot 71^2$. Substitution in §3 yields the following four triples. In particular the first Type II index is exactly $6$.
#tab(($q$,$t$,[Type],[First term],[Middle term],[Last term]),(
 [23], [6], [I], [17,016], [50,339,000], [5,137,673,848,500],
 [23], [6], [II], [17,750], [408,246], [1,811,591,625],
 [71], [18], [I], [17,028], [16,318,500], [1,665,490,587,750],
 [71], [18], [II], [17,250], [1,224,738], [1,760,560,875],
), (0.42fr, 0.42fr, 0.6fr, 1fr, 1.2fr, 1.6fr))

#sec(7, [Formal verification])
The module #code("ErdosStraus.PairedTheorem") states Theorem 1 in rational arithmetic. The theorem #code("paired_fractions_in_progression") excludes small indices even for unordered Type II triples. Applying Mathlib’s Dirichlet theorem gives #code("infinitely_many_paired_primes").

The certificate #code("Certificates/Article.lean") checks the prime, the five exclusions and the four triples above. For $B=10^9$ and $K=500 thin 000$, the separate certificate #code("Certificates/PairedCheck.lean") recovers distinct indices and pairwise disjoint sets from the general count. This last certificate proves existence without exhibiting a particular prime.

#block(above: 8pt, below: 10pt)[
  #set text(size: 10.5pt)
  #lead[Scope of the proof.] The article and Lean files were developed with AI assistance. The Lean kernel checks the formal statements. The comparison with earlier work and the density deduction are separate mathematical arguments.
]
#block(above: 13pt, below: 7pt, sticky:true)[#text(weight:"bold",size:13pt,fill:deep)[References]]
#let bib(n, body) = block(above: 5.0pt,below: 0pt)[
  #set text(size: 10.1pt)
  #set par(leading: 0.46em,justify: false)
  #grid(columns:(20pt,1fr),ref(n),body)
]
#bib(1)[C. Elsholtz and T. Tao. _Counting the number of solutions to the Erdős–Straus equation on unit fractions._ #link(maths + "#page=7")[arXiv:1107.1010], Theorem 1.8 and §2.]
#bib(2)[B. Dahan. _Composite witness sieves, Kneser–Plancherel containers, and the exponent $5/7$ for the Erdős–Straus conjecture._ #link(dahan + "#page=80")[arXiv:2611.08717], Theorem 9.7(a).]
#bib(3)[D. Trybushnyi. _The exponent $3/4$ for the exceptional sets of the equations $K/n=1/x+1/y+1/z$._ #link(tryb + "#page=6")[arXiv:2611.14167v2], Lemma 2.1.]
#bib(4)[_Primes in arithmetic progressions, fixed modulus._ #link(pnt)[Course notes, 2015, §2].]
