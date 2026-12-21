(* ::Package:: *)

(* ::Title:: *)
(*ComplexityRange (1.0.0)*)


(* ::Subtitle:: *)
(*Wolfram Resource Function contributed by Daniele Gregori*)


(* ::Section:: *)
(*Package Header*)


BeginPackage["ComplexityRange`"];


ComplexityRange::usage=
"ComplexityRange[x] generates real numbers with up to complexity level x>=0;
ComplexityRange[x, y] generates real numbers with complexity level between x and y, with 0<=x<=y.";


Begin["`Private`"];


(* ::Section:: *)
(*Definition*)


(* ::Subsection::Closed:: *)
(*Resources*)


(* ::Input::Initialization:: *)
lcrf=ResourceFunction["LeafComplexity","Function"];
leafComplexity=lcrf[##]&;


(* ::Subsection::Closed:: *)
(*Heads*)


(* ::Subsubsection::Closed:: *)
(*Simplification split*)


(* ::Text:: *)
(*Heads of all possible combining functions, split by whether they can lead to simplifications:*)


(* ::Input::Initialization:: *)
heads1={Identity[#]&,Minus[#]&,Exp[#]&,Log[#]&,
Sqrt[#]&,Log2[#]&,CubeRoot[#]&};
heads2={Plus[#,#2]&,Times[#,#2]&,Divide[#,#2]&,Surd[#,#2]&};

headsPlain1=Take[heads1,4];


(* ::Subsubsection::Closed:: *)
(*Head helper*)


(* ::Input::Initialization:: *)
headsSend={Identity->Function[Identity[#]],Minus->Function[Minus[#]],Exp->Function[Exp[#]],Log->Function[Log[#]],Sqrt->Function[Sqrt[#]],Log2->Function[Log2[#]],CubeRoot->Function[CubeRoot[#]],Plus->Function[Plus[#,#2]],Times->Function[Times[#,#2]],Divide->Function[Divide[#,#2]],Surd->Function[Surd[#,#2]]};


(* ::Input::Initialization:: *)
(*the combining functions of a call: all of them, or those given, with Identity always among them.
With Surd, Sqrt and CubeRoot are left out: they are its roots of index 2 and 3*)
headsOf[spec_]:=
With[{heads=If[spec===All,Join[heads1,heads2],DeleteDuplicates@Prepend[spec/.headsSend,Identity[#]&]]},
	If[MemberQ[heads,Surd[#,#2]&],
		DeleteCases[heads,(Sqrt[#]&)|(CubeRoot[#]&)],
		heads]]


(* ::Input::Initialization:: *)
(*with these functions the first range and its opposite have every rational number of complexity up to x*)
headsRational={Identity[#]&,Minus[#]&,Divide[#,#2]&};


(* ::Subsubsection::Closed:: *)
(*Level two*)


(* ::Text:: *)
(*Heads for which nesting level two has a closed form, and heads that give a rational number on two rational numbers:*)


(* ::Input::Initialization:: *)
(*the functions for which nesting level two is computed in closed form: the default ones*)
headsClosed={Identity[#]&,Minus[#]&,Sqrt[#]&,Plus[#,#2]&,Times[#,#2]&,Divide[#,#2]&};
(*the functions that give a rational number on two rational numbers*)
headsRationalValued={Plus[#,#2]&,Times[#,#2]&,Divide[#,#2]&};


(* ::Subsection::Closed:: *)
(*Complexity*)


(* ::Subsubsection:: *)
(*Redefinition*)


(* ::Text:: *)
(*LeafComplexity needs the following fast redefinition:*)


(* ::Input::Initialization:: *)
(*a long list is measured in pieces of 100000 numbers: the leaves of all its numbers, held at once, take about
a kilobyte for each number*)
leafComplexities[list_List,name_,w_]/;Length[list]>10^5:=
	Join@@(leafComplexities[#,name,w]&/@Partition[list,UpTo[10^5]])


(* ::Input::Initialization:: *)
(*the complexities of a list of numbers at once, with the values of LeafComplexity and without calling it:
an integer leaf weighs its absolute value, a head the symbol weight w,
a rational leaf the three weights w, numerator and denominator*)
leafComplexities[list_List,name_,w_]:=
Block[{lv,lens,flat,syms,num,den,rat},

lv=Level[#,{-1}(*leaves*),Heads->True(*heads*)]&/@list(*set of numbers*);
lens=Length/@lv(*number of leaves*);
flat=Flatten[lv];

syms=Select[DeleteDuplicates[Cases[flat,_Symbol]],!NumericQ[#]&];
(*replace symbol heads (only in numerators) by the symbol weight*)
num=Abs[Replace[Numerator[flat],Dispatch[Thread[syms->w]],{1}]];
den=Denominator[flat];
(*rat: 1 for a rational leaf, 0 for the others*)
rat=Unitize[den-1];

Switch[name,
			"LeafProduct",
				Times@@@TakeList[num den w^rat(*rational gets decomposed*),lens],
			"LeafSum",
				Total/@TakeList[num+rat(den+w),lens]]]


(* ::Subsubsection::Closed:: *)
(*Sorting*)


(* ::Text:: *)
(*Helpers for sorting by complexity, by only upper bound or also lower bound:*)


(* ::Input::Initialization:: *)
(*the numbers of a list of complexity from v to x, sorted as SortBy[N@*cf] sorts them;
the complexities are computed before sorting, and only the numbers within the bounds are sorted*)
selectSort[list_List,v_,x_,name_,w_,sortedby_]:=
Block[{sel,csel,keep,ord},

csel=leafComplexities[list,name,w];
keep=Pick[Range[Length[list]],TrueQ[v<=#<=x]&/@csel];
sel=list[[keep]];
csel=csel[[keep]];
ord=Ordering[sel];
sel=sel[[ord]];
csel=csel[[ord]];

Switch[sortedby,
			"Complexity",
					sel[[Ordering[N[csel]]]],
			N|"N",
					SortBy[N]@sel]]



(* ::Subsubsection::Closed:: *)
(*Binary search*)


(* ::Text:: *)
(*Binary search helper, for the windows of level two and for the cut of the higher levels:*)


(* ::Input::Initialization:: *)
(*helper for how many numbers of the sorted list v are at most t*)
countWithin=Compile[{{v,_Real,1},{t,_Real}},
	Module[{lo=0,hi=Length[v],mid=0},
		While[lo<hi,
			mid=Quotient[lo+hi+1,2];
			If[v[[mid]]<=t,lo=mid,hi=mid-1]];
		lo],
	RuntimeAttributes->{Listable}];


(* ::Subsubsection::Closed:: *)
(*Irrationals*)


(* ::Text:: *)
(*Helper to take the irrational part:*)


(* ::Input::Initialization:: *)
(*a number without its rational coefficient: two numbers with the same one simplify under Plus*)
irrationalPart[e_]:=Replace[e,Times[_Integer|_Rational,rest__]:>Times[rest]]


(* ::Subsubsection::Closed:: *)
(*Roots and bounds*)


(* ::Text:: *)
(*Helpers of nesting level two. An algebraic number is a rational number times powers of primes with fractional exponents. Its class is the set of the fractional parts of the exponents: two numbers of a class differ by a rational factor.*)


(* ::Input::Initialization:: *)
(*algebraic numbers: a rational number times powers of rational numbers with rational exponents*)
algebraicQ[e_]:=NumericQ[e]&&FreeQ[e,E|Log|Plus|Complex|DirectedInfinity|Indeterminate|Surd]

(*the exponents of an algebraic number, prime -> exponent*)
primeExponents[n_Integer]:=If[Abs[n]<=1,{},FactorInteger[Abs[n]]]
factorExponents[q:(_Integer|_Rational)]:=Join[primeExponents[Numerator[q]],{#1,-#2}&@@@primeExponents[Denominator[q]]]
factorExponents[Power[b:(_Integer|_Rational),f_Rational]]:={#1,f #2}&@@@factorExponents[b]
exponents[e_]:=
Block[{l},
l=Flatten[factorExponents/@If[Head[e]===Times,List@@e,{e}],1];
If[DuplicateFreeQ[l[[All,1]]],
	AssociationThread[l[[All,1]],l[[All,2]]],
	Merge[Rule@@@l,Total]]]

(*its class: the fractional parts of its exponents, in (0,1). The numbers of a class differ by a rational factor*)
radicalClass[e_]:=KeySort[Select[Mod[exponents[e],1],#!=0&]]


(* ::Text:: *)
(*Bounds for the pairs that can simplify. The complexities of the two operands say nothing here (2^(1/7) 2^(6/7) is 2), so the bounds come from what the two operands share: a prime, an exponent or a logarithm.*)


(* ::Input::Initialization:: *)
(*bounds of the complexity of Times and Divide of two irrational numbers of the first range that share an atom.
primeBound: two algebraic numbers with the prime p, for a list g of exponents of p in the results: p^|g| in the coefficient
if g is an integer; otherwise p^|IntegerPart[g]| in the coefficient, p in a base and FractionalPart[g] as an exponent*)
primeBound["LeafProduct",w_,p_,g_List]:=
	With[{i=IntegerPart[g],f=FractionalPart[g]},
		p^Abs[i](1+Unitize[f](w^2 p Abs[Numerator[f]]Denominator[f]-1))]
primeBound["LeafSum",w_,p_,g_List]:=
	With[{i=IntegerPart[g],f=FractionalPart[g]},
		Unitize[i]p^Abs[i]+Unitize[f](2w+p+Abs[Numerator[f]]+Denominator[f])]

(*otherPrimes: the part of the other primes of an algebraic number of the first range, with exponents ex (positive):
each prime q is in the coefficient with the integer part of its exponent and, if this is not an integer, in a base*)
otherPrimes["LeafProduct",ex_]:=Times@@(#1^Ceiling[#2]&@@@Normal[ex])
otherPrimes["LeafSum",ex_]:=Total[(If[IntegerQ[#2],0,#1]+If[Floor[#2]==0,0,#1^Floor[#2]])&@@@Normal[ex]]

(*powerBound: two algebraic numbers without a common prime and with powers of the same exponent f, of bases b1 and b2:
the two powers become one, with base b1 b2 or b1/b2*)
powerBound["LeafProduct",w_,f_,b1_,b2_]:=w^2 b1 b2 Abs[Numerator[f]]Denominator[f]
powerBound["LeafSum",w_,f_,b1_,b2_]:=2w+b1+b2+Abs[Numerator[f]]+Denominator[f]

(*otherBound: two logarithmic numbers with the same logarithm, the part o of one without it, which stays in the result,
itself or inverted: its complexity or that of its inverse, the least; nothing if o is 1*)
otherBound[name_,w_,o_]:=If[o===1,If[name==="LeafSum",0,1],Min[leafComplexities[{o,1/o},name,w]]]


(* ::Input::Initialization:: *)
(*the largest |n| for which Surd[a, n] can be irrational with complexity up to x, for an algebraic number a
with exponents ex: each prime of a is in a leaf, and the exponent of each prime has a denominator of at least
|n|/|numerator|, so the complexity is at least w^2 rad(a) |n|/m ("LeafProduct") or sopf(a)+2w+1+|n|/m ("LeafSum"),
with m the least |numerator|*)
radicalSurdLimit["LeafProduct",x_,w_,ex_]:=x Min[Abs[Numerator[Values[ex]]]]/(w^2 Times@@Keys[ex])
radicalSurdLimit["LeafSum",x_,w_,ex_]:=(x-Total[Keys[ex]]-2w-1)Min[Abs[Numerator[Values[ex]]]]


(* ::Subsection::Closed:: *)
(*Test*)


(* ::Subsubsection::Closed:: *)
(*Single bound*)


(* ::Text:: *)
(*Slow but sound testing algorithm creating all possible combinations and then filtering them by complexity:*)


(* ::Input::Initialization:: *)
testComplexityRange[x_,opts:OptionsPattern[ComplexityRange]]:=
Block[{rg,curr,basic,select,cf,heads,symweight},

symweight=OptionValue["SymbolWeight"];

cf=Switch[OptionValue[ComplexityFunction],
			"LeafProduct",
				leafComplexity[#,Abs,Times,"SymbolWeights"->{e_?NumericQ:>e,s_Symbol:>symweight}]&,
			"LeafSum",
				-1+leafComplexity[#,Abs,Plus,"SymbolWeights"->{e_?NumericQ:>e,s_Symbol:>symweight}]&];

heads=headsOf[OptionValue["CombiningFunctions"]];

rg=Range[x];
basic=CreateDataStructure["DynamicArray"];

Table[Table[curr=h[rg[[i]]];
			basic["Append",curr],
		{i,Length[rg]}],{h,Intersection[heads,heads1]}];
Table[Table[Table[
		curr=h[rg[[i]],rg[[j]]];
		basic["Append",curr],
	{j,Length[rg]}];
	(*to save memory: every ten million results, only the numbers of complexity up to x are kept.
	The last semicolon is needed: without it Table would hold every array that is replaced*)
	If[basic["Length"]>10^7,
		basic=CreateDataStructure["DynamicArray",Select[DeleteDuplicates[Normal[basic]],cf[#]<=x&]];],
	{i,Length[rg]}],{h,Intersection[heads,heads2]}];

select=Select[DeleteDuplicates[Join[Normal[basic],{0}]],cf[#]<=x&];
SortBy[N@*cf]@select]


(* ::Subsubsection::Closed:: *)
(*Single bound recursive*)


(* ::Text:: *)
(*Same for higher nesting levels:*)


(* ::Input::Initialization:: *)
testComplexityStep[x_,org_List,opts:OptionsPattern[ComplexityRange]]:=
Block[{rg,curr,basic,select,cf,heads,symweight},

(*one more operation on the numbers org of the previous step: on every operand and on every pair*)

symweight=OptionValue["SymbolWeight"];

cf=Switch[OptionValue[ComplexityFunction],
			"LeafProduct",
				leafComplexity[#,Abs,Times,"SymbolWeights"->{e_?NumericQ:>e,s_Symbol:>symweight}]&,
			"LeafSum",
				-1+leafComplexity[#,Abs,Plus,"SymbolWeights"->{e_?NumericQ:>e,s_Symbol:>symweight}]&];

heads=headsOf[OptionValue["CombiningFunctions"]];

rg=DeleteCases[org,0];
basic=CreateDataStructure["DynamicArray"];

(*Quiet: Surd is not defined on every pair of operands*)
Quiet[

Table[Table[curr=h[rg[[i]]];
			basic["Append",curr],{i,Length[rg]}],{h,Intersection[heads,heads1]}];
Table[Table[Table[
			curr=h[rg[[i]],rg[[j]]];
			basic["Append",curr],
{i,Length[rg]}];
(*to save memory: every ten million results, only the real numbers of complexity up to x are kept.*)
If[basic["Length"]>10^7,
	basic=CreateDataStructure["DynamicArray",Select[DeleteDuplicates[Normal[basic]],TrueQ[Element[#,Reals]]&&cf[#]<=x&]];],
{j,Length[rg]}],{h,Intersection[heads,heads2]}];

(*the real numbers of complexity up to x*)
select=Select[DeleteDuplicates[Join[Normal[basic],{0}]],TrueQ[Element[#,Reals]]&&cf[#]<=x&],

{Surd::int,Surd::noneg}];

SortBy[N@*cf]@select]


(* ::Subsubsection::Closed:: *)
(*Double bound recursive*)


(* ::Text:: *)
(*Same with a further lower complexity bound:*)


(* ::Input::Initialization:: *)
testComplexityRange[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]:=
Block[{cf,symweight,range},

(*the numbers of complexity from v of the range up to x, with the operands of x and at every number of operations*)

symweight=OptionValue["SymbolWeight"];

cf=Switch[OptionValue[ComplexityFunction],
			"LeafProduct",
				leafComplexity[#,Abs,Times,"SymbolWeights"->{e_?NumericQ:>e,s_Symbol:>symweight}]&,
			"LeafSum",
				-1+leafComplexity[#,Abs,Plus,"SymbolWeights"->{e_?NumericQ:>e,s_Symbol:>symweight}]&];

range=If[OptionValue["NestingLevel"]===Infinity,
			NestWhile[testComplexityStep[x,#,opts]&,testComplexityRange[x,opts],UnsameQ,All],
			Nest[testComplexityStep[x,#,opts]&,testComplexityRange[x,opts],OptionValue["NestingLevel"]-1]];

Select[range,x>=cf[#]>=v&]]


(* ::Subsection::Closed:: *)
(*Core*)


(* ::Subsubsection::Closed:: *)
(*Surd window*)


(* ::Text:: *)
(*Helper for Surd:*)


(* ::Input::Initialization:: *)
(*the indices k above the largest exponent of n for which Surd[n,k] can have complexity from v to x, {first, last},
for an integer n that is not square-free. With the primes of n grouped by their exponent e, in g groups of product b,
Surd[n,k] is the product of the powers b^(e/k), each with its exponent in lowest terms.
One group: when e and k have a common factor the same number is Surd of a smaller operand with a smaller index;
otherwise the complexity is w^2 b e k ("LeafProduct") or 2w+b+e+k ("LeafSum"), exactly.
More groups: numerator times denominator of each exponent is between k/e and e k, and their sum between 1+k/e and e+k*)
rootWindow["LeafProduct",v_,x_,w_,n_]:=
Block[{fi,es,g,t},
	fi=GatherBy[FactorInteger[n],Last];
	es=fi[[All,1,2]];
	g=Length[fi];
	t=w^(2g+Boole[g>1])Times@@Flatten[fi[[All,All,1]]];
	If[g==1,
		{v,x}/(t First[es]),
		{(Max[v,0]/(t Times@@es))^(1/g),(x Times@@es/t)^(1/g)}]]
rootWindow["LeafSum",v_,x_,w_,n_]:=
Block[{fi,es,g,t},
	fi=GatherBy[FactorInteger[n],Last];
	es=fi[[All,1,2]];
	g=Length[fi];
	t=w Boole[g>1]+2w g+Total[Times@@@fi[[All,All,1]]];
	If[g==1,
		{v,x}-t-First[es],
		{(v-t-Total[es])/g,(x-t-g)/Total[1/es]}]]


(* ::Subsubsection::Closed:: *)
(*Single bound*)


(* ::Text:: *)
(*Upper bound only:*)


(* ::Input::Initialization:: *)
(*one argument: the windows of Core 2 from 0, the lowest complexity*)
iComplexityRange[x_,opts:OptionsPattern[ComplexityRange]]:=iComplexityRange[0,x,opts]



(* ::Subsubsection::Closed:: *)
(*Double bound*)


(* ::Text:: *)
(*Core function for nesting level one.*)


(* ::Text:: *)
(*At nesting level one every scan is a function of one integer operand n. When n does not simplify, it is a leaf of the result, so with "LeafProduct" the complexity is t n, where t is the product of all the other leaves. Knowing t, the operands with a result from v to x are exactly the integers from v/t to x/t, and only those are formed. t is measured, not written by formula: the scan is applied to one sample operand, the result is measured with leafComplexities, and the sample is divided out. The sample must stay in the result as one leaf, whatever the scan. A prime above x never simplifies with any of them: it is not a square or a power of 2, and it has no common factor with any divisor up to x. The gain is that no formula for the complexity of each function is written in the code.*)


(* ::Text:: *)
(*An operand that simplifies with a scan needs no window of its own, because its result is that of another scan: 6/4 is 3/2, in the scan of the halves. So the scans are chosen to cover every result:*)
(*- Divide: for each divisor a scan of the dividends.*)
(*- Sqrt[k^2 s] is k Sqrt[s]: for each k a scan of the square-free s. Sums and products of two integers are integers: n + 1 and n 1 give them all.*)
(*- Log2: the powers of 2 give integers and are added; so is the operand 1 for every function of one operand.*)
(*- Surd[n, k]: for each index k a scan of the square-free n; for the other n, the indices up to the largest exponent of n and those of rootWindow, a window on k from the exponents of the primes of n.*)
(*- CubeRoot[n] is Surd[n, 3] as a function of one operand: a scan of the square-free n; of the other n, those with an exponent of at least 3 and those with the index 3 in the window of rootWindow.*)
(*The fact that everything, also simplifications, is obtained by a scan in a precise window allows to spare computations also with a further lower bound to complexity.*)


(* ::Input::Initialization:: *)
iComplexityRange[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]:=
Block[{symweight,name,heads,lp,rg,len,basic,probe,weights,between,window,free,squarefree,a,b,ks,es,select},

(*the numbers of complexity from v to x, by windows in place of scans.

The operands are the integers 1,...,x. A scan is a function of one operand, like Log[#]&, Divide[#,3]& or Sqrt[4 #]&.
The operand is a leaf of the result, so the result has complexity t n ("LeafProduct") or t+n ("LeafSum"), with t the
weight of the rest of the result. The weight is measured, on a prime above x in place of the operand: then the operands
with a result from v to x are the integers from v/t to x/t, or from v-t to x-t, and no other result is formed.
The operands that simplify with the scan give the results of another scan: 6/4 is 3/2, Sqrt[12] is Sqrt[4 3]*)

symweight=OptionValue["SymbolWeight"];
name=OptionValue[ComplexityFunction];
lp=name==="LeafProduct";

heads=headsOf[OptionValue["CombiningFunctions"]];

rg=Range[x];
len=Length[rg];
basic=CreateDataStructure["DynamicArray"];

(*the weights of a list of scans, from their results on the prime*)
probe=NextPrime[len];
weights[results_]:=
	If[lp,
		leafComplexities[results,name,symweight]/probe,
		leafComplexities[results,name,symweight]-probe];

(*the first and the last operand between the bounds lo and hi: integers of rg, with a tolerance on the bounds,
since every result is measured afterwards*)
(*it may give issues for approximate bounds*)
between[lo_,hi_]:=
	{Clip[If[lp,Ceiling[N[lo](1-10^-9)],Ceiling[N[lo]-10^-9]],{1,Infinity}],
	Clip[If[lp,Floor[N[hi](1+10^-9)],Floor[N[hi]+10^-9]],{-Infinity,len}]};

(*the window of a scan of weight t, or of a list of scans: the first and the last operand with a result from v to x*)
(*transform the bounds v, x*)
window[t_]:=With[{tn=N[t]},If[lp,between[v/tn,x/tn],between[v-tn,x-tn]]];

(*one operand: the operand 1 is no leaf of its results, and it goes with every scan*)
(*plain heads window*)
Table[{a,b}=window[First[weights[{h[probe]}]]];
	basic["Append",h[Join[{1},Range[a,b]]]],
	{h,Intersection[heads,headsPlain1]}];

(*Log2: the powers of 2 give integers*)
If[MemberQ[heads,Log2[#]&]&&len>0,
	{a,b}=window[First[weights[{Log2[probe]}]]];
	basic["Append",Log2[Join[2^Range[0,Floor[Log2[len]]],Range[a,b]]]]];

(*free[[n]] is 1 when n is square-free; squarefree[a,b]: the square-free operands from a to b*)
free=ConstantArray[1,len];
Do[free[[k^2;;;;k^2]]=0,{k,2,Sqrt[len]}];
squarefree[a_,b_]:=If[a<=b,Pick[Range[a,b],free[[a;;b]],1],{}];

(*square roots: every operand is k^2 s with s square-free, and Sqrt[k^2 s] is the simpler k Sqrt[s]: for each k a scan of s.
With Surd they are its roots of index 2, and Sqrt is not among the functions*)
If[MemberQ[heads,Sqrt[#]&]||MemberQ[heads,Surd[#,#2]&],
	ks=Range[Floor[Sqrt[len]]];
	{a,b}=window[weights[Sqrt[ks^2 probe]]];
	b=MapThread[Min,{b,Quotient[len,ks^2]}];
	basic["Append",Table[Sqrt[k^2 Join[{1},squarefree[a[[k]],b[[k]]]]],{k,ks}]]];

(*Plus and Times: the sums and the products of two operands are integers, which Identity gives*)

(*Divide: for each divisor i a scan of the dividends*)
If[MemberQ[heads,Divide[#,#2]&],
	{a,b}=window[weights[Divide[probe,rg]]];
	basic["Append",Table[Divide[Range[a[[i]],b[[i]]],i],{i,Pick[rg,UnitStep[b-a],1]}]]];

If[MemberQ[heads,Surd[#,#2]&]&&len>0,
	(*Surd[n,1] is n, which Identity gives; for each index k from 2 a scan of the square-free n*)
	{a,b}=window[weights[Surd[probe,rg]]];
	basic["Append",Table[Surd[squarefree[a[[k]],b[[k]]],k],{k,Pick[Rest[rg],UnitStep[Rest[b-a]],1]}]];
	(*the n that are not square-free: the indices from 3 to the largest exponent of n, and those above it in the
	window of the root*)
	Do[es=Max[FactorInteger[n][[All,2]]];
		{a,b}=between@@rootWindow[name,v,x,symweight,n];
		basic["Append",Surd[n,Join[Range[3,es],Range[Max[a,es+1,3],b]]]],
		{n,Pick[rg,free,0]}]];

(*CubeRoot[n] is Surd[n,3] as a function of one operand: a scan of the square-free n; of the n that are not square-free,
those with an exponent of at least 3, and those with the index 3 in the window of the root.
With Surd it is not among the functions, and these are the roots of index 3 above*)
If[MemberQ[heads,CubeRoot[#]&]&&len>0,
	{a,b}=window[First[weights[{CubeRoot[probe]}]]];
	basic["Append",CubeRoot[Join[{1},squarefree[a,b]]]];
	Do[es=Max[FactorInteger[n][[All,2]]];
		{a,b}=between@@rootWindow[name,v,x,symweight,n];
		If[es>=3||a<=3<=b,basic["Append",CubeRoot[n]]],
		{n,Pick[rg,free,0]}]];

(*the numbers of complexity from v to x*)
select=DeleteDuplicates@Join[Flatten[Normal[basic]],{0}];
selectSort[select,v,x,name,symweight,OptionValue["SortedBy"]]]



(* ::Subsection::Closed:: *)
(*Nesting*)


(* ::Subsubsection::Closed:: *)
(*Default functions*)


(* ::Text:: *)
(*Nesting level two follows the same idea as Core. The operands are sorted by complexity, and for each operand the others are those of a window: its ends are computed, by a binary search, in place of a loop that ends with Break. The results that simplify are treated apart, by rules of arithmetic. Every result is measured at the end.*)


(* ::Text:: *)
(*With the default functions the first range has rational numbers and square roots, and a number of level two is of one of four kinds: a number of the first range or its opposite, the square root of a square root, a sum that does not simplify, a monomial s u/v Sqrt[k].*)


(* ::Text:: *)
(*The monomials are the results that simplify (6/Sqrt[2] is 3 Sqrt[2]). Each is written once, as the Wolfram Language writes it: a coefficient times a root, which do not simplify, so that the complexity is that of the pair, and for each root the coefficients are those of a window. The monomials are found so, not from the pairs that give them. A monomial is kept if one operation gives it from the first range, which is a lookup.*)


(* ::Input::Initialization:: *)
iComplexityClosed[v_,x_,org_List,opts:OptionsPattern[ComplexityRange]]:=
Block[{symweight,name,lp,vn,xn,rat,irr,pos,crat,cirr,cpos,ord,in1,rad,basic,window,lo,hi,
	probes,t,sq,roots,croots,ok,ri,cs,k1,g,n,q1,q2,q3,hit},

(*nesting level two in closed form, for the functions headsClosed.
org is the first range; the result has the numbers of complexity from v to x that the functions give on every operand
and on every pair of operands of the first range, not sorted and not yet selected by complexity.
The numbers of level two are of four kinds, and no pair of operands is combined to find those that simplify*)

symweight=OptionValue["SymbolWeight"];
name=OptionValue[ComplexityFunction];
lp=name==="LeafProduct";
{vn,xn}=N[{v,x}];

(*the first range: rational numbers and square roots, each by increasing complexity*)
rat=Select[DeleteCases[org,0],MatchQ[#,_Integer|_Rational]&];
irr=Select[org,!MatchQ[#,_Integer|_Rational]&];
crat=N[leafComplexities[rat,name,symweight]];
ord=Ordering[crat];rat=rat[[ord]];crat=crat[[ord]];
cirr=N[leafComplexities[irr,name,symweight]];
ord=Ordering[cirr];irr=irr[[ord]];cirr=cirr[[ord]];

(*in1: the numbers of the first range; rad: the integers whose square root is in the first range*)
in1=AssociationThread[org->1];
rad=AssociationThread[irr^2->1];

basic=CreateDataStructure["DynamicArray"];

(*the window of an operand of complexity t, or of a list of them, in a list of operands of increasing complexities c:
the first and the last position that give with it a pair of complexity from v to x. The pair has one more head,
so its complexity is w c t ("LeafProduct") or w+c+t ("LeafSum"). With a tolerance on the bounds,
since every result is measured afterwards*)
window[c_,t_]:=
	If[lp,
		{1+countWithin[c,vn (1-10^-9)/(symweight t)],countWithin[c,xn (1+10^-9)/(symweight t)]},
		{1+countWithin[c,vn-symweight-t-10^-9],countWithin[c,xn-symweight-t+10^-9]}];

(*1. Identity and Minus: the first range and its opposite, with every rational number of complexity up to x*)
basic["Append",org];
basic["Append",-org];

(*2. Sqrt of a square root*)
basic["Append",Sqrt[irr]];

(*3. Plus of a square root and a rational number, or of two square roots: the sum does not simplify, so its complexity
is that of the pair. For each square root, the rational numbers of its window and the square roots after it of its window*)
If[irr=!={},
	{lo,hi}=window[crat,cirr];
	basic["Append",Table[irr[[i]]+rat[[lo[[i]];;hi[[i]]]],{i,Pick[Range[Length[irr]],UnitStep[hi-lo],1]}]];
	{lo,hi}=window[cirr,cirr];
	lo=MapThread[Max,{lo,Range[2,Length[irr]+1]}];
	basic["Append",Table[irr[[i]]+irr[[lo[[i]];;hi[[i]]]],{i,Pick[Range[Length[irr]],UnitStep[hi-lo],1]}]]];

(*4. Times and Divide with a square root, Sqrt of a rational number, Plus of two square roots of the same integer:
the result is a monomial c Sqrt[k1/g], with k1 and g coprime and square-free and c=s u/v1, u coprime to g and v1 to k1.
Written so, it does not simplify: its complexity is that of the pair of c and the root.
The roots are Sqrt of the rational numbers of the first range with k1 and g square-free. The weight of Sqrt is measured
on primes above x, and it is the least of the three kinds of operand: an integer, the inverse of one, a fraction*)
pos=Pick[rat,Positive[rat]];
cpos=Pick[crat,Positive[rat]];
probes={#,1/#,#/NextPrime[#]}&[NextPrime[x]];
t=N@Min[If[lp,Divide,Subtract][leafComplexities[Sqrt[probes],name,symweight],leafComplexities[probes,name,symweight]]];
sq=DeleteCases[pos[[;;countWithin[cpos,If[lp,xn (1+10^-9)/t,xn-t+10^-9]]]],1];
sq=Pick[sq,Abs[MoebiusMu[Numerator[sq]]MoebiusMu[Denominator[sq]]],1]; (*MoebiusMu[n] is 0 exactly when n has a square factor*)
roots=Sqrt[sq];
croots=N[leafComplexities[roots,name,symweight]];

(*the roots themselves: the coefficient 1 is no leaf of the result*)
basic["Append",roots];

If[roots=!={},

	(*for each root the coefficients of its window: all the monomials at once, ri the root and cs the coefficient of each*)
	{lo,hi}=window[cpos,croots];
	ok=Pick[Range[Length[sq]],UnitStep[hi-lo],1];
	ri=Flatten[Table[ConstantArray[i,hi[[i]]-lo[[i]]+1],{i,ok}]];
	cs=pos[[Flatten[Table[Range[lo[[i]],hi[[i]]],{i,ok}]]]];
	k1=Numerator[sq][[ri]];
	g=Denominator[sq][[ri]];

	(*u coprime to g and v1 to k1: no factor of the coefficient goes into the root*)
	ok=Pick[Range[Length[ri]],GCD[Numerator[cs],g]GCD[Denominator[cs],k1],1];
	{ri,cs,k1,g}=#[[ok]]&/@{ri,cs,k1,g};
	n=Length[ri];

	(*a monomial is taken if one operation gives it from the first range, which is a lookup; hit: the monomials found.
	Times[a Sqrt[k],q], Divide[a Sqrt[k],q] and Divide[q,a Sqrt[k]], with k=k1 g and q in the first range:
	q is q1/a, a q2 or a q3, with the sign of the monomial*)
	q1=cs/g;
	q2=g/cs;
	q3=cs k1;

	Do[
		hit=ConstantArray[0,n];

		(*for each a, the monomials not yet found whose a Sqrt[k] is in the first range*)
		Do[
			ok=Pick[Range[n],(1-hit)UnitStep[x-a^2 k1 g],1];
			ok=Pick[ok,Lookup[rad,a^2 k1[[ok]]g[[ok]],0],1];
			hit[[ok]]=Unitize[Lookup[in1,s q1[[ok]]/a,0]+Lookup[in1,s a q2[[ok]],0]+Lookup[in1,s a q3[[ok]],0]],
		{a,Floor[Sqrt[x/2]]}];

		If[s==1,
			(*Sqrt[q]*)
			ok=Pick[Range[n],hit,0];
			hit[[ok]]=Lookup[in1,cs[[ok]]^2 k1[[ok]]/g[[ok]],0];
			(*Divide[Sqrt[n],Sqrt[m]], with n=u^2 k1 d and m=g v1^2 d for some d: only for the monomials that nothing else gives*)
			ok=Pick[Range[n],hit,0];
			hit[[ok]]=MapThread[
				Function[{u,v1,k,d},
					Boole@AnyTrue[Range[Floor[x/Max[u^2 k,d v1^2]]],KeyExistsQ[rad,u^2 k #]&&KeyExistsQ[rad,d v1^2 #]&]],
				{Numerator[cs[[ok]]],Denominator[cs[[ok]]],k1[[ok]],g[[ok]]}]];

		ok=Pick[Range[n],hit,1];
		basic["Append",s cs[[ok]]roots[[ri[[ok]]]]],
	{s,{1,-1}}]];

DeleteDuplicates@Flatten[{Normal[basic],0}]]


(* ::Subsubsection::Closed:: *)
(*Shared atoms*)


(* ::Text:: *)
(*The pairs of irrational operands that share a prime, an exponent or a logarithm, each kind under a bound of its own. It is part 6 of the nine parts below.*)


(* ::Input::Initialization:: *)
iComplexityShared[x_,ops_List,heads_List,name_,w_]:=
Block[{times,divide,lp,xn,real,a,b,k,jmax,aops,aex,byPrime,mem,up,rp,byT,ts,gs,c1,c2,lims,ok,pr,i1,j1,oth,sel,
	byPower,lg,byLog,rho,ordl},

(*part 6 of iComplexityFull: Times and Divide of two irrational operands that share an atom, which can be simpler
than the pair: only the pairs whose bound is within x. ops: the irrational operands of the first range.
Two powers of E give a power of E, which is in the first range or is the inverse of one, given by part 4:
these pairs are not formed*)

times=MemberQ[heads,Times[#,#2]&];
divide=MemberQ[heads,Divide[#,#2]&];
If[!(times||divide)||Length[ops]<2,Return[{}]];

lp=name==="LeafProduct";
xn=N[x](1+10^-9);

real=CreateDataStructure["DynamicArray"];

aops=Select[ops,algebraicQ];
aex=exponents/@aops;

(*6a. two algebraic operands with a common prime p: p has in the result the sum or the difference of their exponents,
and the other primes of each keep theirs, except those of both. The operands with p are grouped by their exponent of p:
for two groups the part of p in the bound is one number, which leaves a limit for the part of the other primes.
Only the pairs of operands of two groups with a limit are looked at, all at once*)
byPrime=GroupBy[Flatten[MapIndexed[Thread[Keys[#1]->First[#2]]&,aex]],First->Last];
Do[mem=byPrime[p];
	If[Length[mem]>1,
		up=otherPrimes[name,KeyDrop[#,p]]&/@aex[[mem]];
		rp=Times@@Keys[KeyDrop[#,p]]&/@aex[[mem]];

		(*the pairs of groups {c1,c2} and, for each, the limits of the part of the other primes with Times and with Divide*)
		byT=GroupBy[Range[Length[mem]],aex[[mem[[#]],Key[p]]]&];
		ts=Keys[byT];
		gs=Values[byT];
		{c1,c2}=Transpose[Flatten[Table[{i,j},{i,Length[ts]},{j,i,Length[ts]}],1]];
		lims=Floor[If[lp,x/#,x-#]]&/@
			{primeBound[name,w,p,ts[[c1]]+ts[[c2]]],primeBound[name,w,p,ts[[c1]]-ts[[c2]]]};
		lims=Transpose[{If[times,lims[[1]],0 c1-1],If[divide,lims[[2]],0 c1-1]}];
		ok=Pick[Range[Length[c1]],UnitStep[(Max/@lims)-If[lp,1,0]],1];

		(*the pairs of operands of these pairs of groups, each with its two limits*)
		pr=Table[If[c1[[q]]==c2[[q]],Subsets[gs[[c1[[q]]]],{2}],Tuples[{gs[[c1[[q]]]],gs[[c2[[q]]]]}]],{q,ok}];
		lims=Join@@MapThread[ConstantArray[#1,Length[#2]]&,{lims[[ok]],pr}];
		pr=Join@@pr;

		If[pr=!={},
			{i1,j1}=Transpose[pr];
			oth=If[lp,
				Quotient[up[[i1]]up[[j1]],GCD[up[[i1]],up[[j1]]]^2],
				(up[[i1]]+up[[j1]])(1-Unitize[GCD[rp[[i1]],rp[[j1]]]-1])];
			If[times,
				sel=Pick[pr,UnitStep[lims[[All,1]]-oth],1];
				If[sel=!={},real["Append",aops[[mem[[sel[[All,1]]]]]]aops[[mem[[sel[[All,2]]]]]]]]];
			If[divide,
				sel=Pick[pr,UnitStep[lims[[All,2]]-oth],1];
				If[sel=!={},
					a=aops[[mem[[sel[[All,1]]]]]];
					b=aops[[mem[[sel[[All,2]]]]]];
					real["Append",a/b];
					real["Append",b/a]]]]],
{p,Keys[byPrime]}];

(*6b. two algebraic operands without a common prime, with powers of the same exponent f: by increasing base,
the bases after that of i up to the last one within powerBound*)
byPower=GroupBy[Flatten[MapIndexed[Function[{e1,k1},
	Cases[If[Head[e1]===Times,List@@e1,{e1}],Power[base_Integer,expo_Rational]:>{expo,{base,First[k1]}}]],aops],1],First->Last];
Do[mem=SortBy[byPower[f],First];
	Do[jmax=countWithin[N[powerBound[name,w,f,mem[[i,1]],mem[[i+1;;,1]]]],xn];
		a=aops[[mem[[i,2]]]];
		b=aops[[mem[[i+1;;i+jmax,2]]]];
		If[times,real["Append",a b]];
		If[divide,real["Append",a/b];real["Append",b/a]],
	{i,Length[mem]-1}],
{f,Keys[byPower]}];

(*6c. two logarithmic operands with the same logarithm: what one has without it stays in the result, or its inverse,
so the complexity is at least the product (the sum with "LeafSum") of the otherBound of the two;
by increasing otherBound, those after i up to the last one within x*)
lg=Select[ops,!FreeQ[#,Log]&];
byLog=GroupBy[Flatten[MapIndexed[Thread[Union[Cases[{#1},_Log,Infinity]]->First[#2]]&,lg]],First->Last];
Do[mem=byLog[l];
	rho=N[otherBound[name,w,lg[[#]]/.l->1]&/@mem];
	ordl=Ordering[rho];
	mem=mem[[ordl]];
	rho=rho[[ordl]];
	k=countWithin[rho,If[lp,xn/rho,N[x]-rho+10^-9]];
	Do[a=lg[[mem[[i]]]];
		b=lg[[mem[[i+1;;k[[i]]]]]];
		If[times,real["Append",a b]];
		If[divide,real["Append",a/b];real["Append",b/a]],
	{i,Pick[Range[Length[mem]],UnitStep[k-Range[Length[mem]]-1],1]}],
{l,Keys[byLog]}];

Normal[real]]


(* ::Subsubsection::Closed:: *)
(*Radicals*)


(* ::Text:: *)
(*One part of level two with the other roots, which come with Surd or CubeRoot, is found as part 4 above: the products of a rational number and a root, class by class, with the window of the coefficients and a lookup in the first range. It is part 9 of the nine parts below.*)


(* ::Input::Initialization:: *)
iComplexityRadicals[x_,org_List,heads_List,name_,w_]:=
Block[{times,divide,lp,xn,in1,rad,byClass,classes,pos,cpos,Rs,cfR,t,n,k,sig,R,ps,cs,sc,rho,rhoc,hit,basic},

(*Times and Divide of a rational number and an algebraic irrational number of the first range, in closed form.
For each class of the first range and its complement, the numbers c R of the class with complexity up to x:
R has the exponents f or f-1, and c=s u/v has no prime of exponent f in v and no prime of exponent f-1 in u.
Written so, c R does not simplify, and its complexity is that of the pair: for each R, the coefficients of a window
of the rational numbers by increasing complexity.
A number is taken if one operation gives it from the first range: c R/r, r/(c R) or c R r' in the first range,
for r of the class and r' of the complement class*)

times=MemberQ[heads,Times[#,#2]&];
divide=MemberQ[heads,Divide[#,#2]&];
If[!(times||divide),Return[{}]];

lp=name==="LeafProduct";
xn=N[x](1+10^-9);

in1=AssociationThread[Select[org,MatchQ[#,_Integer|_Rational]&]->1];
rad=Select[org,!MatchQ[#,_Integer|_Rational]&&algebraicQ[#]&];
byClass=GroupBy[rad,radicalClass];
classes=Union[Keys[byClass],1-#&/@Keys[byClass]];

(*the coefficients: the positive rational numbers of complexity up to x, which are the first range of Divide*)
pos=DeleteCases[iComplexityRange[x,"CombiningFunctions"->{Divide},ComplexityFunction->name,"SymbolWeight"->w],0];
cpos=N[leafComplexities[pos,name,w]];

basic=CreateDataStructure["DynamicArray"];

(*the numbers R of every class, {class, sig, R}: sig is 0 for the exponent f of a prime and 1 for f-1*)
Rs=Flatten[Table[{k,sig,Times@@MapThread[Power,{Keys[k],Values[k]-sig}]},{k,classes},{sig,Tuples[{0,1},Length[k]]}],1];
If[Rs==={},Return[{}]];
cfR=leafComplexities[Rs[[All,3]],name,w];

(*the weight of R as a factor, without the head Times that it shares with the result, and the last coefficient
of its window. The coefficient 1 is no leaf of the result: it is taken when R itself is within x*)
t=N[MapThread[If[Head[#1]===Times,If[lp,#2/w,#2-w],#2]&,{Rs[[All,3]],cfR}]];
n=MapThread[Max,{countWithin[cpos,If[lp,xn/(w t),xn-w-t]],UnitStep[xn-N[cfR]]}];

Do[
	{k,sig,R}=Rs[[q]];
	ps=Keys[k];
	cs=pos[[;;n[[q]]]];
	cs=Pick[cs,GCD[Denominator[cs],Times@@Pick[ps,sig,0]]GCD[Numerator[cs],Times@@Pick[ps,sig,1]],1];

	(*the rational numbers that take R to the numbers of its class, and to those of the complement class*)
	rho=R/Lookup[byClass,Key[k],{}];
	rhoc=R Lookup[byClass,Key[1-k],{}];
	Do[
		sc=s cs;
		hit=ConstantArray[0,Length[sc]];
		If[times,Do[hit+=Lookup[in1,sc r,0],{r,rho}]];
		If[divide,
			Do[hit+=Lookup[in1,1/(sc r),0],{r,rho}];
			Do[hit+=Lookup[in1,sc r,0],{r,rhoc}]];
		basic["Append",Pick[sc,Unitize[hit],1]R],
	{s,{1,-1}}],
{q,Pick[Range[Length[Rs]],Unitize[n],1]}];

Normal[basic]]


(* ::Subsubsection::Closed:: *)
(*Other functions*)


(* ::Text:: *)
(*With any other list of functions level two has nine parts. Parts 1 to 4 are every operand, the pairs of complexity within the bound (for each operand the first ones by increasing complexity) and the pairs that always simplify. Parts 5 to 9 are the pairs that can simplify, found by what the two operands share (an irrational part, a prime, an exponent, a logarithm, a head), each with a bound of its own; the roots with a rational number are in closed form. Only real results are formed: the operands of Sqrt, Log, Log2 and Surd are chosen so.*)


(* ::Input::Initialization:: *)
iComplexityFull[x_,org_List,opts:OptionsPattern[ComplexityRange]]:=
Block[{rg,crg,ord,ratq,posq,all,irr,nirr,pos,npos,within,k,m,real,name,lp,heads,symweight,
	times,divide,plus,surd,ops,same,a,b,ds,tim,bound,alg,ints,odd,nmax},

(*nesting level two for any list of combining functions.
org is the first range; the result has the numbers that the functions give on its operands and on their pairs, not sorted
and not yet selected by complexity.
Parts 1 to 4: every operand, the pairs of complexity within x, and the pairs that always simplify.
Parts 5 to 9: the pairs that can simplify, whatever their complexity, each kind with a bound of its own*)

symweight=OptionValue["SymbolWeight"];
name=OptionValue[ComplexityFunction];
lp=name==="LeafProduct";

heads=headsOf[OptionValue["CombiningFunctions"]];

times=MemberQ[heads,Times[#,#2]&];
divide=MemberQ[heads,Divide[#,#2]&];
plus=MemberQ[heads,Plus[#,#2]&];
surd=MemberQ[heads,Surd[#,#2]&];

(*operands: by increasing complexity and without 0; crg their complexities*)
rg=DeleteCases[org,0];
If[rg==={},Return[{0}]];
crg=N[leafComplexities[rg,name,symweight]];
ord=Ordering[crg];
rg=rg[[ord]];
crg=crg[[ord]];

(*how many operands of a list of increasing complexities c make, with an operand of complexity t or with each of a list
of them, a pair of complexity within the bound: the complexity of a pair, before the operation, is c t ("LeafProduct")
or c+t ("LeafSum"). By binary search, and with a tolerance, since every result is measured afterwards*)
within[c_,t_,bound_]:=countWithin[c,If[lp,N[bound](1+10^-9)/t,N[bound]-t+10^-9]];

(*two rational operands give with Plus, Times and Divide a rational number of the first range, which Identity gives:
these pairs are not formed. irr: the irrational operands, nirr[[m]] how many of them among the first m operands*)
ratq=MatchQ[#,_Integer|_Rational]&/@rg;
all=Range[Length[rg]];
irr=Pick[all,ratq,False];
nirr=Accumulate[Boole[!#&/@ratq]];

(*Sqrt, Log and Log2 are real on the positive operands, the other functions of one operand (CubeRoot too) on every operand;
Surd[a,n] for an integer n, and for an even n on the positive a.
pos: the positive operands, npos[[m]] how many of them among the first m operands*)
posq=Positive[N[rg]];
pos=Pick[all,posq];
npos=Accumulate[Boole[posq]];

real=CreateDataStructure["DynamicArray"];

(*1. one operand: every operand*)
Do[real["Append",h[If[MemberQ[{Sqrt[#]&,Log[#]&,Log2[#]&},h],rg[[pos]],rg]]],
{h,Intersection[heads,heads1]}];

(*2. two operands: the pairs of complexity within x. The operands are by increasing complexity, so the operands
that go with the operand i are the first k[[i]]; with Plus and Times, which are symmetric, those up to i*)
k=within[crg,crg,x];
Do[m=If[h===(Divide[#,#2]&),k,MapThread[Min,{k,all}]];
	real["Append",
		Table[h[rg[[If[ratq[[i]],irr[[;;nirr[[m[[i]]]]]],all[[;;m[[i]]]]]]],rg[[i]]],{i,Pick[all,Unitize[m],1]}]],
{h,Intersection[heads,headsRationalValued]}];

If[surd,
	real["Append",
		Table[Surd[rg[[If[EvenQ[rg[[i]]],pos[[;;npos[[k[[i]]]]]],all[[;;k[[i]]]]]]],rg[[i]]],
			{i,Pick[all,Unitize[k]Boole[IntegerQ/@rg],1]}]]];

(*2c. Divide by 1/n when Times is not a function: a/(1/n) is n a, which can be simpler than the pair, since the leaf 1
of the divisor goes. The divisor counts as the factor n*)
If[divide&&!times,
	ds=Cases[rg,Rational[1,_]];
	If[ds=!={}&&irr=!={},
		k=within[crg[[irr]],N[Denominator[ds]],x];
		real["Append",Table[rg[[irr[[;;k[[i]]]]]]/ds[[i]],{i,Length[ds]}]]]];

(*3. each operand with itself*)
Do[real["Append",h[rg[[irr]],rg[[irr]]]],
{h,Intersection[heads,headsRationalValued]}];
If[surd,
	ints=Select[rg,IntegerQ[#]&&(OddQ[#]||Positive[#])&];
	real["Append",Surd[ints,ints]]];

(*4. the operands 1 and -1 with every operand: with "LeafSum" the leaf 1 can disappear, as in Divide[1, E^7].
Surd[a,1] is a and Surd[a,-1] is 1/a*)
Do[If[MemberQ[rg,o],
	Do[real["Append",{h[o,rg[[irr]]],h[rg[[irr]],o]}],
	{h,Intersection[heads,headsRationalValued]}];
	If[surd,real["Append",Surd[rg,o]]]],
{o,{1,-1}}];

ops=rg[[irr]];

(*5. Plus of two irrational operands with the same irrational part*)
If[plus&&Length[ops]>1,
	same=Union@@(Subsets[#,{2}]&/@Values[PositionIndex[irrationalPart/@ops]]);
	If[same=!={},real["Append",ops[[same[[All,1]]]]+ops[[same[[All,2]]]]]]];

(*6. Times and Divide of two irrational operands that share an atom, which can be simpler than the pair*)
real["Append",iComplexityShared[x,ops,heads,name,symweight]];

(*7. Times and Divide of two irrational operands with head Times: the result has one head Times less than the pair,
so its complexity can be that of the pair divided by the weight ("LeafProduct") or less the weight ("LeafSum");
by increasing complexity, the pairs of i end at the first one above that bound*)
tim=Select[irr,Head[rg[[#]]]===Times&];
bound=Switch[name,"LeafProduct",symweight x,"LeafSum",x+symweight];
If[tim=!={},
	k=within[crg[[tim]],crg[[tim]],bound];
	Do[a=rg[[tim[[i]]]];
		b=rg[[tim[[i;;k[[i]]]]]];
		If[times,real["Append",a b]];
		If[divide,real["Append",a/b];real["Append",b/a]],
	{i,Pick[Range[Length[tim]],UnitStep[k-Range[Length[tim]]],1]}]];

(*8. Surd of an algebraic operand a, which can be simpler than the pair (Surd[4/9,2] is 2/3): the indices n by increasing |n|,
up to the limit. With "LeafProduct" not the roots of the positive integers: Surd[Surd[m,k],n] is Surd[m,k n], whose
complexity is at least its index in lowest terms, so it is in the first range; with n negative it is its inverse,
which Surd[a,-1] gives in part 4*)
If[surd,
	alg=Select[rg,algebraicQ[#]&&Abs[#]!=1&];
	If[lp,alg=Select[alg,Negative[#]||Min[exponents[#]]<0&]];
	ints=SortBy[Select[rg,IntegerQ[#]&&Abs[#]>=2&],Abs];
	odd=Select[ints,OddQ];
	If[alg=!={}&&ints=!={},
		nmax=N[radicalSurdLimit[name,x,symweight,exponents[#]]&/@alg];
		k=MapThread[If[Positive[#1],#2,#3]&,{alg,countWithin[N[Abs[ints]],nmax],If[odd==={},0 nmax,countWithin[N[Abs[odd]],nmax]]}];
		real["Append",Table[Surd[alg[[i]],If[Positive[alg[[i]]],ints,odd][[;;k[[i]]]]],{i,Pick[Range[Length[alg]],Unitize[k],1]}]]]];

(*9. Times and Divide of a rational operand and an algebraic irrational operand, in closed form*)
real["Append",iComplexityRadicals[x,rg,heads,name,symweight]];

DeleteDuplicates[Flatten[{Normal[real],0}]]]


(* ::Subsubsection::Closed:: *)
(*Choice*)


(* ::Text:: *)
(*The closed form with the default functions, the nine parts with any other list.*)


(* ::Input::Initialization:: *)
(*nesting level two, the numbers of complexity up to x*)
iComplexityRange2[x_,opts:OptionsPattern[ComplexityRange]]:=iComplexityRange2[0,x,opts]

(*with a lower bound: the operands are all the numbers of the first range. In the closed form the windows have a first
operand too; of the results only the numbers of complexity from v are sorted*)
iComplexityRange2[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]:=
Block[{org,heads,name,symweight},

symweight=OptionValue["SymbolWeight"];
name=OptionValue[ComplexityFunction];

heads=Intersection[headsOf[OptionValue["CombiningFunctions"]],Join[heads1,heads2]];

(*the first range, by the windows*)
org=iComplexityRange[x,opts];

selectSort[
	If[heads===Sort[headsClosed],
		iComplexityClosed[v,x,org,opts],
		iComplexityFull[x,org,opts]],
	v,x,name,symweight,OptionValue["SortedBy"]]]


(* ::Subsection::Closed:: *)
(*Higher nesting*)


(* ::Subsubsection::Closed:: *)
(*Helpers*)


(* ::Text:: *)
(*Simple number helpers:*)


(* ::Input::Initialization:: *)
(*the parts of a number: the terms of a sum, the factors of a product, the primes of a rational number*)
terms[e_]:=If[Head[e]===Plus,List@@e,{e}]
factors[e_]:=If[Head[e]===Times,List@@e,{e}]
primes[q_]:=DeleteCases[Join[FactorInteger[Numerator[q]][[All,1]],FactorInteger[Denominator[q]][[All,1]]],1|-1]
rationalQ[e_]:=MatchQ[e,_Integer|_Rational]


(* ::Subsubsection::Closed:: *)
(*Complexity weights*)


(* ::Text:: *)
(*The complexity of a pair can be predicted without forming it. Three weights predict the new complexity: they are what that number will contribute to the complexity of a result when it is combined at the next step.*)


(* ::Input::Initialization:: *)
(*the weights of a list of operands, {as a term of a sum, as a factor of a product, as a divisor}: the complexity
of the operand, or of its inverse for a divisor, without what the result of the operation does not keep.
The head of a sum or of a product is shared with the result; the factor 1 disappears;
with "LeafSum" the numerator 1 of a coefficient disappears into the coefficient of the other operand.
The complexity of a pair that does not simplify is then w u1 u2 ("LeafProduct") or u1+u2+w ("LeafSum").*)
operandWeights[list_List,name_,w_(*SymbolWeight*)]:=
Block[{c,inv,cinv,sum,prod,iprod,one,coef,unit,iunit,weights},

c=leafComplexities[list,name,w];
inv=1/list;
cinv=leafComplexities[inv,name,w];

sum=Boole[Head[#]===Plus&/@list];
prod=Boole[Head[#]===Times&/@list];
iprod=Boole[Head[#]===Times&/@inv];
one=Boole[#===1&/@list];

weights=N@Switch[name,
			"LeafProduct",
				{c/w^sum,c/w^(prod+one),cinv/w^(iprod+one)},
			"LeafSum",
				coef=Which[rationalQ[#],#,Head[#]===Times&&rationalQ[First[#]],First[#],True,0]&;
				unit=Boole[Abs[Numerator[coef[#]]]===1&/@list]-one;
				iunit=Boole[Abs[Numerator[coef[#]]]===1&/@inv]-one;
				{c-w sum,c-w prod-(w+1)one-unit,cinv-w iprod-(w+1)one-iunit}];

{weights,
inv(*The inverses are returned too, for later convenience of the caller*)}]


(* ::Subsubsection::Closed:: *)
(*Cut*)


(* ::Text:: *)
(*The results h[a,b] of the pairs whose predicted complexity is within x. The a and the b are sorted by increasing weight: each a takes only the first b, up to the limit set by its weight, and the a stop at the first one that has no b.*)


(* ::Input::Initialization:: *)
(*the cut: the results h[a,b] of the pairs of predicted complexity within x, for a in left and b in right.
lw, rw: the weights of left and right as in operandWeights; bound: from the weight of a, the largest weight of b.
The a and the b go by increasing weight. The b of an a end at the last one within its limit, and the a end
at the first one that has no b: the limits go down, so the a after it have none. No pair above x is formed*)
cutPairs[h_,left_List,lw_List,right_List,rw_List,bound_(*function defined in growRange*)]:=
Block[{lo,ro,ls,rs,k},

If[left==={}||right==={},Return[{}]];

(*differently from Sort, Ordering can be applied to another list*)
lo=Ordering[lw];
ro=Ordering[rw];
ls=left[[lo]];
rs=right[[ro]];
k=countWithin[rw[[ro]],bound[lw[[lo]]]];

Reap[
	Do[
		If[k[[i]]==0,Break[]];
		Sow[h[ls[[i]],rs[[;;k[[i]]]]]],
	{i,Length[ls]}]][[2]]]



(* ::Text:: *)
(*cutMixed is a wrapper around cutPairs: it does the same cut, but leaves out the pairs of two rational operands. So every pair is cut except rational with rational. Those pairs are left out because the prediction does not apply to them. Two rationals always combine into one rational. They are handled elsewhere in grow.*)


(*the same for operands given by their positions in rg, with the weights lw and rw, without the pairs of two rational
operands; ratq: which operands are rational; bound: the limits from the weights*)
cutMixed[h_,rg_List,ratq_List,lpos_List,lw_List,rpos_List,rw_List,bound_]:=
Block[{irr,rat,rirr},

irr=Pick[Range[Length[lpos]],ratq[[lpos]],False];
rat=Pick[Range[Length[lpos]],ratq[[lpos]],True];
rirr=Pick[Range[Length[rpos]],ratq[[rpos]],False];

{cutPairs[h,rg[[lpos[[irr]]]],lw[[irr]],rg[[rpos]],rw,bound],
cutPairs[h,rg[[lpos[[rat]]]],lw[[rat]],rg[[rpos[[rirr]]]],rw[[rirr]],bound]}]


(* ::Subsubsection::Closed:: *)
(*Atoms*)


(* ::Text:: *)
(*Atoms find the pairs that simplify, which the cut cannot predict. (e.g.*)
(*3 Sqrt[2]*Sqrt[2] Log[3]=6 Log[3] predicted by the cut 9216,measured 72).*)


(* ::Text:: *)
(*Two operands can simplify only if they share something. That something is called an atom, and pairs with a common atom are combined separately, under a more generous prediction (the flowers).*)


(* ::Input::Initialization:: *)
(*the atoms of a factor, {atom, kind, exponent}: two factors with a common atom combine, and the result can be simpler
than the two.
A rational number has its primes: 6/Sqrt[2] is 3 Sqrt[2]. A root of a rational number has its primes too,
and for each of them the family of the roots of that prime, where it meets only other roots: two roots with
a common prime can become one, as 6^(1/8)/3^(1/4) is (2/3)^(1/8).
A power has its base, or the atoms of its base: E^2 E^3 is E^5.
A power with an exponent that is not an integer has also the exponent, up to its sign: 2^E 3^E is 6^E.
Any other factor is an atom itself*)
(*exponent and radical are inert labels*)
atoms[q:(_Integer|_Rational)]:={#,"prime",Null}&/@primes[q]
atoms[Power[b:(_Integer|_Rational),e_Rational]]:=Join[
	{#,"root",Null}&/@primes[b],
	{radical[#],"radical",Null}&/@primes[b],
	{{exponent[Abs[e]],"exponent",e}}]
atoms[Power[b_,e_]]:=DeleteDuplicates@Join[
	{First[#],"part",Null}&/@(Join@@(atoms/@factors[b])),
	If[IntegerQ[e],{},{{exponent[If[TrueQ[N[e]<0],-e,e]],"exponent",e}}]]
atoms[f_]:={{f,"part",Null}}

(*the atom of a term: the term without its coefficient. Sqrt[2]+3 Sqrt[2] is 4 Sqrt[2]*)
termAtoms[_Integer|_Rational]:={}
termAtoms[t_]:={{irrationalPart[t],"part",Null}}


(* ::Text:: *)
(*atomTable builds, for a list of operands, an index from each atom to the operands that have it, with a reduced weight for each: the operand weight without what the operand can lose when its part with that atom combines.*)


(* ::Input::Initialization:: *)
(*the atoms of a list of operands: atom -> {positions, weights}, the weight of each operand without what it can lose
when its part with the atom combines with a part of another operand.
A rational number loses the prime: as a factor ("LeafProduct"), or the leaf with the prime divided by it ("LeafSum").
With coef (Exp, Log or Log2 among the functions) it loses the power of the prime, and the weight of a fraction when
the power is its denominator: Log[2]^2/16 and 32 give 2 Log[2]^2; with "LeafSum" the leaf without the power, and all of
it when the rest is 1, which merges into the other coefficient: (7/2)/(Log[2]/2) is 7/Log[2].
A root of a rational number loses the whole root with "LeafSum". With "LeafProduct" it loses the primes of its base up to
the prime: a number that has them all loses them together (Surd[100,5]/10 is 10^(-3/5), without the 10), and the root
counts for them. It also loses the numerator of its exponent when this becomes smaller: Surd[32,6]/2 is 2^(-1/6),
and 2^(5/6) is 5 times as complex.
In the family of the roots of a prime a root is lost whole: of two roots with a common prime one can disappear
into the other (in 6^(1/8)/3^(1/4) the root of 3 is gone), or both into a rational number. With "LeafSum" the root is
lost whole in the family of the prime already, and the family of the roots is left out.
Two powers with the same exponent become one, a^e b^e=(a b)^e: the pair loses the head of a power and an exponent,
and the head of the product when the two powers are its only factors; each operand has half of the loss.
Any other part is lost whole: the factor or the term with the atom.
With coef, in the flowers of the atoms other than primes an operand loses also its rational part: the coefficients of
two operands can cancel while other parts merge, (Sqrt[E]/2) (-2 Sqrt[5]) is -Sqrt[5 E].
list: the operands; pos: their positions; u: their weights; parts: factors or terms; coef: the rules of the coefficients.
The second table is the same: every part of a new operand flowers, a rational one too (Log[2]/2 and Sqrt[2] give
Log[2]/Sqrt[2], Log[2]/2 and Log[3]/2 give Log[2] Log[3]/4)*)
atomTable[list_List,pos_List,u_List,parts_,atomsOf_,name_,w_,coef_]:=
Block[{lp,ats,ps,flat,cf,idx,ent,cexp,lost,table,t,rc},

lp=name==="LeafProduct";
ats=If[lp,atomsOf,DeleteCases[atomsOf[#],{_radical,__}]&];

ps=parts/@list;
flat=Flatten[ps,1];
If[flat==={},Return[{<||>,<||>}]];
cf=N[leafComplexities[flat,name,w]];
idx=Flatten[MapThread[ConstantArray[#1,Length[#2]]&,{Range[Length[list]],ps}]];

cexp[e_]:=cexp[e]=N[First[leafComplexities[{e},name,w]]];

lost[f_,{p_,"prime",_},cc_]:=
	If[coef,
		With[{pk=p^IntegerExponent[Numerator[f]Denominator[f],p],d=Denominator[f]},
			If[lp,
				pk If[d==pk,w,1],
				(*the leaf without the power of p: a rest 1 merges into the other coefficient*)
				With[{r=If[Divisible[Numerator[f],p],f/pk,f pk]},cc-If[Abs[r]==1,0,Abs[Numerator[r]]+If[Denominator[r]>1,Denominator[r]+w,0]]]]],
		If[lp,p,(1-1/p)If[Divisible[Numerator[f],p],Abs[Numerator[f]],Denominator[f]]]];
lost[Power[b_,e_],{p_,"root",_},cc_]:=If[lp,Times@@Select[primes[b],#<=p&]Max[1,Abs[Numerator[e]]/(Denominator[e]-Abs[Numerator[e]])],cc];
lost[_,{_,"exponent",e_},_]:=If[lp,Sqrt[w^2 cexp[e]],w+cexp[e]/2];
lost[_,_,cc_]:=cc;

(*{{atom, operand}, loss}, one for each atom of each part*)
ent=Flatten[MapThread[Function[{f,i,cc},{{First[#],i},N[lost[f,#,cc]]}&/@ats[f]],{flat,idx,cf}],1];
If[ent==={},Return[{<||>,<||>}]];

(*an operand with the same atom in several parts loses them all*)
ent=GroupBy[ent,First->Last,If[lp,Max[1,Times@@#]&,Total]];

(*with coef, in the flowers of the atoms other than primes an operand loses also its rational part (coefficient or term)*)
If[coef,
	rc=ConstantArray[If[lp,1.,0.],Length[list]];
	Do[If[rationalQ[flat[[j]]],rc[[idx[[j]]]]=If[lp,rc[[idx[[j]]]]cf[[j]],rc[[idx[[j]]]]+cf[[j]]]],{j,Length[flat]}];
	ent=Association[KeyValueMap[#1->If[IntegerQ[First[#1]],#2,If[lp,#2 rc[[Last[#1]]],#2+rc[[Last[#1]]]]]&,ent]]];

table[e_]:=GroupBy[Normal[e],
	(#[[1,1]]&)->({pos[[#[[1,2]]]],If[lp,u[[#[[1,2]]]]/#[[2]],u[[#[[1,2]]]]-#[[2]]]}&),
	Transpose];

t=table[ent];
{t,t}]


(* ::Subsubsection::Closed:: *)
(*Surd*)


(* ::Input::Initialization:: *)
(*the largest |n| for which Surd[a,n] can have complexity up to x. The exponents of a are divided by n, so the result has
an exponent of denominator at least |n|/m, with m the least numerator of the exponents of a, and it keeps the base of a:
the primes of its numbers and its other bases. Its complexity is then at least w^2 base |n|/m ("LeafProduct")
or base+2w+1+|n|/m ("LeafSum").
Surd[a,1] is a and Surd[a,-1] its inverse: the limit is at least 1.
A power with an exponent that is not rational has no limit: Surd divides the exponent, which can simplify with n,
and the result is not the operand under a root: Surd[2^Sqrt[6],2] is 2^Sqrt[3/2], Surd[4^(1/Log[2]),-4] is 2^(-1/(2 Log[2])).
An operand with such a factor goes with every integer of the range, whose absolute values are up to x*)
surdExponents[q:(_Integer|_Rational)]:=Join[FactorInteger[Numerator[q]][[All,2]],FactorInteger[Denominator[q]][[All,2]]]
surdExponents[Power[b:(_Integer|_Rational),f_Rational]]:=f surdExponents[b]
surdExponents[Power[_,f:(_Integer|_Rational)]]:={f}
surdExponents[e_Times]:=Flatten[surdExponents/@List@@e]
surdExponents[_]:={1}

surdBase[q:(_Integer|_Rational),name_,w_]:=If[name==="LeafProduct",Times,Plus]@@primes[q]
surdBase[Power[b_,_Integer|_Rational],name_,w_]:=surdBase[b,name,w]
surdBase[e_Times,name_,w_]:=If[name==="LeafProduct",Times,Plus]@@(surdBase[#,name,w]&/@List@@e)
surdBase[e_,name_,w_]:=First[leafComplexities[{e},name,w]]

irrationalPowerQ[a_]:=MemberQ[factors[a],Power[_,Except[_Integer|_Rational]]]

surdLimit[_,_,_,1|-1]:=1
surdLimit[_,x_,_,_?irrationalPowerQ]:=x
surdLimit["LeafProduct",x_,w_,a_]:=
	With[{ex=surdExponents[a]},
		Max[1,x Min[Abs[Numerator[ex]]]/(w^2 surdBase[a,"LeafProduct",w])]]
surdLimit["LeafSum",x_,w_,a_]:=
	With[{ex=surdExponents[a]},
		Max[1,(x-surdBase[a,"LeafSum",w]-2w-1)Min[Abs[Numerator[ex]]]]]


(* ::Subsubsection::Closed:: *)
(*Monomials*)


(* ::Text:: *)
(*A monomial of square roots is a rational number times powers of rational numbers whose exponents have a power of 2 as denominator, like 3 Sqrt[2], (2/3)^(1/4) or -Sqrt[3]/2^(3/8). Times and Divide of two monomials give a monomial, and these are most of the pairs that simplify (6/Sqrt[2] is 3 Sqrt[2]).*)


(* ::Text:: *)
(*As at nesting level two, the monomials are not sought among the pairs that give them. Each is written once, as the Wolfram Language writes it: a coefficient times powers that do not simplify, so that the complexity is that of the parts, and the bases and the coefficients are those of a window. A monomial is kept if one operation gives it from two monomials of the range, which is a lookup.*)


(* ::Input::Initialization:: *)
(*the depth of a monomial of square roots: the largest k with an exponent of denominator 2^k, 0 for a rational number;
-1 for any other number*)
sqrtDepth[_Integer|_Rational]:=0
sqrtDepth[Power[_Integer|_Rational,e_Rational]]:=With[{k=IntegerExponent[Denominator[e],2]},If[Denominator[e]==2^k,k,-1]]
sqrtDepth[e_Times]:=With[{d=sqrtDepth/@List@@e},If[Min[d]<0,-1,Max[d]]]
sqrtDepth[_]:=-1


(* ::Input::Initialization:: *)
(*the monomials of square roots of depth from 1 to k, as the Wolfram Language writes them: every one of complexity
up to x is among the results, with others above x and with repetitions, so the results are to be measured.
rats: the rational numbers of complexity up to x, without 0.
A monomial is a product of powers that do not simplify, alone or with a coefficient: its complexity is that of its parts,
with the head of the product counted once.
1. The powers: for each exponent a/2^j the bases of a window of the positive rational numbers, with the weight of the power
measured on a prime above x; with the exponent -a/2^j too, since a power of 1/n is written as a power of n.
2. The sets of powers, by increasing complexity: each set with every power after its last one up to the limit of its
weight, which is the product ("LeafProduct") or the sum ("LeafSum") of the complexities of its powers.
3. The coefficients: for each set, the rational numbers up to the limit of its weight*)
monomialRange[k_,x_,rats_List,name_,w_]:=
Block[{lp,xn,bound,rs,crs,ord,ok,pos,cpos,p,t,powers,cs,sets,us,roots,ur,last,next},

lp=name==="LeafProduct";
xn=N[x];

(*the largest complexity c of one more factor, from the weight u of the others: the product has complexity w u c
("LeafProduct") or w+u+c ("LeafSum")*)
bound=If[lp,xn (1+10^-9)/(w #)&,xn-w-#+10^-9&];

(*the rational numbers by increasing complexity; pos: the positive ones without 1, the bases of the powers*)
crs=N[leafComplexities[rats,name,w]];
ord=Ordering[crs];rs=rats[[ord]];crs=crs[[ord]];
ok=Select[Range[Length[rs]],rs[[#]]>0&&rs[[#]]!=1&];
pos=rs[[ok]];cpos=crs[[ok]];

(*1. the powers of complexity up to x, by increasing complexity*)
p=NextPrime[x];
powers=Table[
	t=If[lp,Divide,Subtract]@@N[leafComplexities[{p^e,p},name,w]];
	With[{qs=pos[[;;countWithin[cpos,If[lp,xn (1+10^-9)/t,xn-t+10^-9]]]]},{qs^e,qs^-e}],
	{e,Range[2^k-1]/2^k}];
powers=Cases[DeleteDuplicates[Flatten[powers]],Power[_,_Rational]];
If[powers==={},Return[{}]];
cs=N[leafComplexities[powers,name,w]];
ok=Pick[Range[Length[powers]],UnitStep[xn(1+10^-9)-cs],1];
ord=ok[[Ordering[cs[[ok]]]]];
powers=powers[[ord]];cs=cs[[ord]];

(*2. the sets of powers, as lists of positions, and their weights us; roots and ur: all the sets found*)
sets=List/@Range[Length[powers]];us=cs;
roots={};ur={};
While[sets=!={},
	roots=Join[roots,sets];ur=Join[ur,us];
	last=countWithin[cs,bound[us]];
	next=Flatten[MapThread[
		Function[{set,u,l},{Append[set,#],If[lp,u cs[[#]],u+cs[[#]]]}&/@Range[Last[set]+1,l]],
		{sets,us,last}],1];
	sets=next[[All,1]];us=next[[All,2]]];

(*3. the product of the powers of each set, alone and with each coefficient of its window*)
last=countWithin[crs,bound[ur]];
Join[
	Times@@@(powers[[#]]&/@roots),
	Flatten[MapThread[Times@@Prepend[powers[[#1]],rs[[;;#2]]]&,{roots,last}]]]]


(* ::Input::Initialization:: *)
(*the new monomials of a level: the monomials of square roots of complexity up to x that are not in the range and that
Times or Divide give from two monomials of the range.
rg: the operands, which are the numbers of the range without 0; depth: their depths; seen: the range;
times: whether Times is among the functions (Divide is).
A candidate t is kept if, for an operand a, the other operand of a pair that gives t is in the range: t/a for Times[a,b],
a/t for Divide[a,b], t a for Divide[b,a]. The depth of a product or of a quotient is at most that of its deeper operand,
so the operands a are those at least as deep as t: one of the two operands of every pair is among them.
The operands go by decreasing depth, and the loop ends at the first one that has no candidate left*)
monomialStep[x_,rg_List,depth_List,seen_,times_,name_,w_]:=
Block[{cand,dc,n,hit,ok,ops,others},

(*the candidates: the monomials up to the largest depth of the operands, not in the range, of complexity up to x*)
cand=DeleteDuplicates[monomialRange[Max[depth],x,Pick[rg,depth,0],name,w]];
cand=Pick[cand,Lookup[seen,cand,False],False];
cand=Pick[cand,TrueQ[#<=x]&/@leafComplexities[cand,name,w]];
If[cand==={},Return[{}]];

dc=sqrtDepth/@cand;
n=Length[cand];
hit=ConstantArray[0,n];

(*the other operand, from the candidate and the operand a*)
others=Join[If[times,{#1/#2&},{}],{#2/#1&,#1 #2&}];

ops=Pick[Range[Length[rg]],UnitStep[depth-Min[dc]],1];
ops=ops[[Ordering[-depth[[ops]]]]];

Do[
	(*the candidates not yet found that are not deeper than the operand*)
	ok=Pick[Range[n],hit+UnitStep[dc-depth[[i]]-1],0];
	If[ok==={},Break[]];
	hit[[ok]]=Unitize[Total[Boole[Lookup[seen,#[cand[[ok]],rg[[i]]],False]]&/@others]],
{i,ops}];

Pick[cand,hit,1]]


(* ::Subsubsection:: *)
(*Growth*)


(* ::Text:: *)
(*Implementation of the nesting levels above two, for any list of functions: after the first range the operands are any numbers, and the range grows step by step from level two of the closed forms.*)


(* ::Text:: *)
(*The operands are sorted by weight, and for each first operand the second operands are those up to a certain weight, found by a binary search; the loop ends with Break at the first operand that has no partner. No pair predicted above x is formed.*)


(* ::Text:: *)
(*The new operands of a level join in blocks of 1000, and the results of each block are measured before the next block is formed. The results of a level are millions for some thousands of new numbers: only the new numbers are kept, so the memory in use is that of one block and not of the whole level. A pair of new operands of two blocks is formed once, when the later one joins.*)


(* ::Text:: *)
(*A pair with a common atom can be simpler than predicted: 6/Sqrt[2] is predicted 192 and is 3 Sqrt[2], 96. This is called a flower. Such pairs are formed when the prediction without the parts that carry the atom is within x. The atoms that flower are those of all the parts of the new operands, rational parts too. With Exp, Log or Log2 the coefficients of two operands can cancel while other parts merge, (Sqrt[E]/2) (-2 Sqrt[5]) is -Sqrt[5 E]: the flowers count then the whole power of a prime and the rational parts.*)


(* ::Text:: *)
(*With Minus and Divide among the functions every rational number of complexity up to x is an operand, and the monomials of square roots have at every level the closed form of level two (subsubsection Monomials): the flowers of Times and Divide leave out the pairs of two monomials, which are most of them, and the new monomials of a level are found by windows and lookups.*)


(* ::Input::Initialization:: *)
(*the growth of the first range org: the numbers of complexity up to x after "NestingLevel" operations, not sorted.
org2: the range of level two by the closed forms*)
growRange[org_List,org2_,x_,opts:OptionsPattern[ComplexityRange]]:=
Block[{symweight,name,steps,heads,lp,plus,times,divide,surd,unary,sums,skip,bound,
	rg,ratq,depth,uP,uT,uD,slim,famP,famT,famD,seen,extend,flowers,grow,select,
	seeds,fresh,s,coef},

(*any number of operations, and Infinity: the operations go on until the range does not change.
Nesting level two has its own closed forms (subsection Nesting), and the growth starts from it: they are exact, and
faster than a first step of the growth.

The range grows like a forest from the seeds 1,...,x.
With Identity among the functions the numbers of a step are numbers of the next ones, so each step combines only
the new numbers of the step before, with themselves and with all the others: the other pairs have been combined before.
The cut: a pair is combined only if the complexity predicted from the weights of its two operands is within x.
The prediction is exact when the result does not simplify.
The flowers: the pairs that can simplify are those with a common atom, and they are combined when the complexity
predicted without the parts that carry the atom is within x. Every part of a new operand flowers. A rational part too:
Log[2]/2 and Sqrt[2] give Log[2]/Sqrt[2]. And a part that older operands have: two new operands can give a new number
through parts that were both there before, as Log2[Log[2]] and -Log[2] give -Log[Log[2]]/Log[2]^2 through 1/Log[2].
Every result is then measured: those of complexity up to x are the new numbers.
The blocks: the new operands of a level join 1000 at a time, and each block is combined with itself and with all
the operands that joined before it, those of the blocks before among them. Its results are measured, and only the new
numbers kept, before the next block is formed: the results of a whole level are never held at once.
A pair of new operands of two blocks is combined when the later one joins, as first and as second operand.
The monomials: Times and Divide of two monomials of square roots give a monomial, and most flowers are such pairs.
When every rational number is an operand (skip) these pairs are left out of the flowers, and the new monomials of
a level are found after its blocks in closed form: written by windows, kept by a lookup (monomialStep)*)

symweight=OptionValue["SymbolWeight"];
name=OptionValue[ComplexityFunction];
steps=OptionValue["NestingLevel"];

heads=headsOf[OptionValue["CombiningFunctions"]];

lp=name==="LeafProduct";
plus=MemberQ[heads,Plus[#,#2]&];
times=MemberQ[heads,Times[#,#2]&];
divide=MemberQ[heads,Divide[#,#2]&];
surd=MemberQ[heads,Surd[#,#2]&];

(*the functions of one operand; the results of Identity are the operands*)
unary=DeleteCases[Intersection[heads,heads1],Identity[#]&];

(*the sums with a common part, c t+d t=(c+d) t, are sought also when Times is among the functions: the product (c+d) t
needs c+d, which can be missing, and the sum can have other terms: (Log[2]-2)+Log[2]/2 is (3 Log[2])/2-2*)
sums=plus;

(*with Exp, Log or Log2 the operands can have E or a logarithm, and coefficients that cancel while other parts merge:
(Log[2]^2/16) 32 is 2 Log[2]^2, (Sqrt[E]/2) (-2 Sqrt[5]) is -Sqrt[5 E]. The flowers count then whole powers of primes and
the rational parts (atomTable)*)
coef=AnyTrue[{Exp[#]&,Log[#]&,Log2[#]&},MemberQ[heads,#]&];

(*two rational operands give a rational number: with Identity, Minus and Divide every rational number of complexity
up to x is in the range after two operations, and these pairs are skipped.
The monomials of square roots have then a closed form: their bases and their coefficients are operands*)
skip=SubsetQ[heads,headsRational];

(*the largest weight of the second operand of a pair, from the weights of the first*)
bound=If[lp,
		N[(1+10^-9)x/(symweight #)]&,
		N[x-symweight-#+10^-9]&];

(*the operands rg, without 0, with their depths as monomials, their weights, their atoms and their parts*)
rg={};ratq={};depth={};uP={};uT={};uD={};slim={};famP=<||>;famT=<||>;famD=<||>;

(*new operands join the others: their positions, and the atoms of their parts
{of terms, of factors, of factors of the inverse}*)
extend[list_]:=
	Block[{pos,u,inv,tab},
		pos=Length[rg]+Range[Length[list]];
		{u,inv}=operandWeights[list,name,symweight];
		rg=Join[rg,list];
		ratq=Join[ratq,rationalQ/@list];
		depth=Join[depth,sqrtDepth/@list];
		uP=Join[uP,u[[1]]];
		uT=Join[uT,u[[2]]];
		uD=Join[uD,u[[3]]];
		If[surd,slim=Join[slim,N[surdLimit[name,x,symweight,#]&/@list]]];
		tab={If[sums,atomTable[list,pos,u[[1]],terms,termAtoms,name,symweight,coef],{<||>,<||>}],
			If[times||divide,atomTable[list,pos,u[[2]],factors,atoms,name,symweight,coef],{<||>,<||>}],
			If[divide,atomTable[inv,pos,u[[3]],factors,atoms,name,symweight,coef],{<||>,<||>}]};
		(*the new members of each atom join the others*)
		famP=Merge[{famP,tab[[1,1]]},MapThread[Join,#]&];
		famT=Merge[{famT,tab[[2,1]]},MapThread[Join,#]&];
		famD=Merge[{famD,tab[[3,1]]},MapThread[Join,#]&];
		{pos,tab[[All,2]]}];

(*the flowers of h: for each atom of the parts of the new operands, the results h[a,b] of the new operands a that
have it with the operands b that have it, by the weights without the parts with the atom.
q: the operands whose pairs with one another are left out, as the rational ones in cutMixed*)
flowers[h_,tab_,fam_,q_]:=
	KeyValueMap[
		Function[{key,m},
			With[{f=Lookup[fam,key,{{},{}}]},
				cutMixed[h,rg,q,m[[1]],m[[2]],f[[1]],f[[2]],bound]]],
		tab];

(*one block of a step: the results of the new operands of the block, at the positions pos; tabP, tabT, tabD: the atoms
of their parts. The operands before them (old) are those of the levels before and of the blocks before*)
grow[pos_,{tabP_,tabT_,tabD_}]:=
	Block[{new,all,old,results,rats,ints,nints,k,monoq},

		new=rg[[pos]];
		all=Range[Length[rg]];
		old=Range[First[pos]-1];

		results=CreateDataStructure["DynamicArray"];

		(*Quiet: Surd is not defined on every pair of operands*)
		Quiet[

		(*1. one operand: every function on the new operands*)
		Do[results["Append",h/@new],{h,unary}];

		(*2. two operands: the cut. The new operands with every operand, as first and as second operand*)
		If[plus,
			results["Append",cutMixed[Plus,rg,ratq,pos,uP[[pos]],all,uP,bound]]];
		If[times,
			results["Append",cutMixed[Times,rg,ratq,pos,uT[[pos]],all,uT,bound]]];
		If[divide,
			results["Append",cutMixed[Divide,rg,ratq,pos,uT[[pos]],all,uD,bound]];
			results["Append",cutMixed[Divide[#2,#1]&,rg,ratq,pos,uD[[pos]],old,uT[[old]],bound]]];

		(*3. two rational operands, when these pairs are not skipped: every pair with a new one*)
		If[!skip,
			rats=Pick[rg,ratq];
			Do[If[plus,results["Append",r+rats]];
				If[times,results["Append",r rats]];
				If[divide,results["Append",{r/rats,rats/r}]],
			{r,Pick[new,ratq[[pos]]]}]];

		(*4. each new operand with itself, a pair that always simplifies*)
		If[plus,results["Append",new+new]];
		If[times,results["Append",new new]];
		If[divide,results["Append",1]];

		(*4b. -1 with each new operand: (-1)/(-a) is 1/a, without the leaf -1 and the head Times, which the cut predicts
		w times too complex; a number 1/a that only this pair gives at its level needs -a before a*)
		If[KeyExistsQ[seen,-1],
			If[times,results["Append",-new]];
			If[divide,results["Append",{-1/new,-new}]]];

		(*5. the flowers: the pairs with a common atom, which can be simpler than predicted, when the atom is
		in a part of a new operand. As in 2, with the atoms of the inverse for a divisor.
		With skip the flowers of Times and Divide leave out the pairs of two monomials of square roots: their results
		are monomials, found in closed form after the blocks of the level*)
		monoq=If[skip,NonNegative[depth],ratq];
		If[sums,
			results["Append",flowers[Plus,tabP,famP,ratq]]];
		If[times,
			results["Append",flowers[Times,tabT,famT,monoq]]];
		If[divide,
			results["Append",flowers[Divide,tabT,famD,monoq]];
			results["Append",flowers[Divide[#2,#1]&,tabD,famT,monoq]]];

		(*6. Surd with an integer operand, by increasing |n| up to the limit of the first operand (every integer for
		a power with an exponent that is not rational): the new operands with every integer, the old ones with the new integers*)
		ints=If[surd,Select[all,IntegerQ[rg[[#]]]&],{}];
		If[ints=!={},
			ints=ints[[Ordering[Abs[rg[[ints]]]]]];
			k=countWithin[N[Abs[rg[[ints]]]],slim[[pos]]+10^-9];
			Do[If[k[[i]]>0,results["Append",Surd[new[[i]],rg[[ints[[;;k[[i]]]]]]]]],{i,Length[pos]}];
			nints=rg[[Select[ints,#>=First[pos]&]]];
			If[nints=!={},
				Do[results["Append",Surd[rg[[i]],Select[nints,Abs[#]<=slim[[i]]+10^-9&]]],{i,old}]]],

		{Surd::int,Surd::noneg}];

		Flatten[Normal[results]]];

(*the new numbers among the results: those that are not in the range, of complexity up to x and real*)
select[results_]:=
	Block[{l},
		l=DeleteDuplicates[results];
		l=Pick[l,Lookup[seen,l,False],False];
		l=Pick[l,TrueQ[#<=x]&/@leafComplexities[l,name,symweight]];
		Select[l,TrueQ[Element[#,Reals]]&]];

(*the seeds are old operands: their results are the first range. Its other numbers are the new operands*)
seen=AssociationThread[org->True];
seeds=Range[x];
extend[seeds];
fresh=DeleteCases[Complement[org,seeds],0];

(*level two by the closed forms: the numbers of the first range are old operands too, and the new ones are those of level two*)
extend[fresh];
fresh=DeleteCases[Complement[org2,org],0];
AssociateTo[seen,Thread[fresh->True]];
s=2;
(*a level: the new operands join in blocks of 1000, and the new numbers of each block are selected before the next
block joins. The same number can come from two blocks. With skip, the new monomials of the level come after its blocks,
when every number of the range is an operand*)
While[s<steps&&fresh=!={},
	fresh=DeleteDuplicates[Join[
		Join@@(select[grow@@extend[#]]&/@Partition[fresh,UpTo[1000]]),
		If[skip,monomialStep[x,rg,depth,seen,times,name,symweight],{}]]];
	AssociateTo[seen,Thread[fresh->True]];
	s++];

Keys[seen]]


(* ::Input::Initialization:: *)
(*the first range by the core of one operation, level two by the closed forms, the growth, and the numbers sorted*)
iComplexityGrowth[x_,opts:OptionsPattern[ComplexityRange]]:=iComplexityGrowth[0,x,opts]

(*with a lower bound. The operands of every step are all the numbers of complexity up to x, so the growth is the same,
and of the last range only the numbers of complexity from v are sorted*)
iComplexityGrowth[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]:=
	selectSort[growRange[iComplexityRange[x,opts],iComplexityRange2[x,opts],x,opts],
		v,x,OptionValue[ComplexityFunction],OptionValue["SymbolWeight"],OptionValue["SortedBy"]]


(* ::Subsection::Closed:: *)
(*Main*)


(* ::Text:: *)
(*The main function and options. Nesting level one is computed by the windows, level two by the closed forms, the higher levels by the growth:*)


(* ::Input::Initialization:: *)
ClearAll[ComplexityRange];

Options[ComplexityRange]={
ComplexityFunction->"LeafProduct","SymbolWeight"->2,"CombiningFunctions"->{Minus,Sqrt,Plus,Times,Divide},"SortedBy"->"Complexity","NestingLevel"->1,"Test"->False};

ComplexityRange::cfunction="`1` is not a value of ComplexityFunction: use \"LeafProduct\" or \"LeafSum\".";

(*the complexity functions are two: any other value of the option ends with a message and a failure*)
invalidComplexityQ[opts___]:=
	!MatchQ[OptionValue[ComplexityRange,{opts},ComplexityFunction],"LeafProduct"|"LeafSum"]

invalidComplexityFailure[opts___]:=
	With[{cf=OptionValue[ComplexityRange,{opts},ComplexityFunction]},
		ResourceFunction["ResourceFunctionMessage"][ComplexityRange::cfunction,cf];
		Failure["InvalidComplexityFunction",<|"MessageTemplate":>ComplexityRange::cfunction,"MessageParameters"->{cf}|>]]

ComplexityRange[x_?NumericQ,opts:OptionsPattern[ComplexityRange]]/;invalidComplexityQ[opts]:=invalidComplexityFailure[opts]
ComplexityRange[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]/;invalidComplexityQ[opts]:=invalidComplexityFailure[opts]

ComplexityRange::weight="\"SymbolWeight\" -> `1` is not a number of at least 1.";

(*the weight of a head is at least 1: with a smaller weight a number can be simpler than its parts*)
invalidWeightQ[opts___]:=!TrueQ[OptionValue[ComplexityRange,{opts},"SymbolWeight"]>=1]

invalidWeightFailure[opts___]:=
	With[{w=OptionValue[ComplexityRange,{opts},"SymbolWeight"]},
		ResourceFunction["ResourceFunctionMessage"][ComplexityRange::weight,w];
		Failure["InvalidSymbolWeight",<|"MessageTemplate":>ComplexityRange::weight,"MessageParameters"->{w}|>]]

ComplexityRange[x_?NumericQ,opts:OptionsPattern[ComplexityRange]]/;invalidWeightQ[opts]:=invalidWeightFailure[opts]
ComplexityRange[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]/;invalidWeightQ[opts]:=invalidWeightFailure[opts]

ComplexityRange::infinite="With \"SymbolWeight\" -> `1` the numbers within a complexity bound can be infinitely many, and \"NestingLevel\" -> Infinity does not end: use a weight above 1 or a finite level.";

(*with "LeafProduct" and the weight 1 a head costs nothing: 1+Sqrt[2], 1/(1+Sqrt[2]), 1+1/(1+Sqrt[2]), ... have the
complexity of Sqrt[2], and the range never stops growing*)
infiniteRangeQ[opts___]:=
	OptionValue[ComplexityRange,{opts},"NestingLevel"]===Infinity&&
	OptionValue[ComplexityRange,{opts},ComplexityFunction]==="LeafProduct"&&
	TrueQ[OptionValue[ComplexityRange,{opts},"SymbolWeight"]<=1]

infiniteRangeFailure[opts___]:=
	With[{w=OptionValue[ComplexityRange,{opts},"SymbolWeight"]},
		ResourceFunction["ResourceFunctionMessage"][ComplexityRange::infinite,w];
		Failure["InfiniteRange",<|"MessageTemplate":>ComplexityRange::infinite,"MessageParameters"->{w}|>]]

ComplexityRange[x_?NumericQ,opts:OptionsPattern[ComplexityRange]]/;infiniteRangeQ[opts]:=infiniteRangeFailure[opts]
ComplexityRange[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]/;infiniteRangeQ[opts]:=infiniteRangeFailure[opts]

ComplexityRange[x_?NumericQ,opts:OptionsPattern[ComplexityRange]]:=
With[{recsteps=OptionValue["NestingLevel"]},
If[!OptionValue["Test"],
	Which[recsteps==1,
			iComplexityRange[x,opts],
		recsteps==2,
			iComplexityRange2[x,opts],
		True,
			iComplexityGrowth[x,opts]],
	If[recsteps===Infinity,
		NestWhile[testComplexityStep[x,#,opts]&,testComplexityRange[x,opts],UnsameQ,All],
		Nest[testComplexityStep[x,#,opts]&,testComplexityRange[x,opts],recsteps-1]]]]

ComplexityRange[v_,x_?NumericQ,opts:OptionsPattern[ComplexityRange]]:=
If[!OptionValue["Test"],
	Which[OptionValue["NestingLevel"]==1,
			iComplexityRange[v,x,opts],
		OptionValue["NestingLevel"]==2,
			iComplexityRange2[v,x,opts],
		True,
			iComplexityGrowth[v,x,opts]],
	testComplexityRange[v,x,opts]]


(* ::Section:: *)
(*Package Footer*)


End[];
EndPackage[];
