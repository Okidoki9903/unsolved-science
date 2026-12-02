using System;
using System.Collections.Generic;

public class Front39
{
    struct Row {
        public int near, core, q, signature;
        public Row(int a,int b,int c,int d){near=a;core=b;q=c;signature=d;}
    }
    static int bit(int x,int p){return (x>>p)&1;}
    static bool contains(int signature,int delta){return ((signature>>5) & (1<<(delta+1)))!=0;}
    static bool compatible(int a,int b){return contains(a,(b&31)-1)&&contains(b,(a&31)-1);}
    // All walks in units relative to k: S(k+t)=k+offset[t+7].
    static bool fronts(int rho,int[] offset,int bonuses){
        int hb=0, ob=0;
        for(int t=-5;t<=0;t++){
            int j=t+7;
            if(3*t<=rho-4){
                int b=t+5-offset[j];
                if(b==0||b==1)hb|=1<<b;
            }
            int bo=rho-2*t-offset[j];
            if(bo==0||bo==1)ob|=1<<bo;
        }
        for(int x=0;x<4;x++)
            if((((x<2?hb:ob)>>bit(bonuses,x))&1)==0)return false;
        return true;
    }
    static int signature(int rho,int[] offset,int b){
        if(!fronts(rho,offset,b))return -1;
        int delta=-99;
        for(int t=-6;t<=0;t++)if(2*t+offset[t+7]==rho-1)delta=rho-2-3*t;
        if(delta< -1||delta>19)return -1;
        int mask=(1<<21)-1;
        for(int j=0;j<2;j++){
            int hb=bit(b,j),part=0;
            for(int t=-6;t<=2;t++){
                int f=t-offset[t+7]-hb+5;
                if(2*t+offset[t+7]+hb<=rho+1 && f>=-1&&f<=19)part|=1<<(f+1);
            }
            mask&=part;
        }
        return (mask<<5)|(delta+1);
    }
    static int[] Make(int q,int x){
        int[] a=new int[15];a[7]=q;
        for(int i=6;i>=0;i--)a[i]=a[i+1]+bit(x,i);
        for(int i=7;i<14;i++)a[i+1]=a[i]-bit(x,i);
        return a;
    }
    static bool deletion(int m,int k,int p,int cut,int bonus,int[] a,int[] tmp){
        // The shortened half uses the old L counts (new physical left), including
        // the old R at the centre. Recompute each affected interval directly.
        int rho=2*m-3*k;
        for(int t=-5;t<=0;t++){
            int j=k+t;
            int at=j>p?1:0;
            tmp[7+t]=rho-t-at-a[7+t+at]-(j<=p?1-cut:0);
        }
        // Extract the four actual post-deletion unit letters at m-3,...,m.
        int b=0;
        for(int j=0;j<4;j++){
            int i=m-3+j;
            b|=(1-bit(bonus,2+j+(i>=p?1:0)))<<j;
        }
        bool h=false, o=false;
        for(int letter=0;letter<2;letter++){
            bool hh=true,oo=true;
            for(int t=-5;t<=0;t++){
                if(3*t<=rho-4 && t+5-tmp[7+t]==letter)hh=false;
                if(rho-2*t-tmp[7+t]==letter)oo=false;
            }
            if(cut==1 && tmp[7]+letter>=0 && hh && (bit(b,0)==letter||bit(b,1)==letter))h=true;
            if(oo && (bit(b,2)==letter||bit(b,3)==letter))o=true;
        }
        if (m==22) return o && ((cut==0 && p>=k-2 && p<=m) || (cut==1 && p>=m-2 && p<=m));
        if (m==23 || m==26) return (h && p>=k-3) || (o && ((cut==0 && p>=k-2) || (cut==1 && p==k-2)));
        if (m==18 || m==21 || m==24) return cut==0 && o && p>=k-2;
        if (m==25 || m==28) return (h && p>=k) || (o && (cut==0 || (m-2<=p && p<=m)));
        if (m==27) return cut==0 && o;
        if (m==29 || m==32) return h || (o && (cut==0 || p==k-2));
        return h||o;
    }
    public static void Main(string[] args){
        if (args.Length==0){for(int i=39;i<=41;i++)Console.WriteLine(Run(i));return;}
        if (args.Length==1 && args[0]=="recipes"){
            foreach(int m in new int[]{22,23,26})Console.WriteLine(Run(m));
            return;
        }
        if (args.Length==1 && args[0]=="supplement"){
            foreach(int m in new int[]{18,21,24,25,28})Console.WriteLine(Run(m));
            return;
        }
        if (args.Length!=1 || args[0]!="bridge")throw new ArgumentException("expected bridge, supplement or recipes");
        Console.WriteLine(Run(27));
        for(int i=29;i<=38;i++)Console.WriteLine(Run(i));
    }
    public static string Run(int m){
        int k=(2*m-1)/3,rho=2*m-3*k;
        var bank=new List<Row>();var tags=new HashSet<int>();
        for(int x=0;x<(1<<14);x++)for(int q=-8;q<=10;q++){
            int[] a=Make(q,x);
            for(int core=0;core<16;core++){
                int tag=signature(rho,a,core);
                if(tag>=0){bank.Add(new Row(x,core,q,tag));tags.Add(tag);}
            }
        }
        var live=new HashSet<int>();
        foreach(int a in tags)foreach(int b in tags)if(compatible(a,b)){live.Add(a);break;}
        var unclear=new HashSet<int>(); var residual=new List<Row>();var remtags=new HashSet<int>();
        long tested=0;int[] temp=new int[15];
        foreach(var rec in bank){
            if(!live.Contains(rec.signature))continue;
            int[] a=Make(rec.q,rec.near);
            for(int ext=0;ext<16;ext++){
                int mid=(rec.core<<2)+(ext&3)+((ext>>2)<<6); bool clear=false;tested++;
                for(int j=0;j<7&&!clear;j++)if(bit(mid,j)==bit(mid,j+1))
                    clear=deletion(m,k,m-5+j,bit(mid,j),mid,a,temp);
                for(int j=0;j<13&&!clear;j++)if(bit(rec.near,j)==bit(rec.near,j+1))
                    clear=deletion(m,k,k-7+j,bit(rec.near,j),mid,a,temp);
                bool flipped=(mid & (mid>>1))!=0 || (rec.near & (rec.near>>1))!=0;
                if(m==18 || m==21 || m==22 || m==23 || m==24 || m==26){
                    flipped=false;
                    for(int j=0;j<7;j++)if(m-5+j>=k-2 && (m!=22 || m-5+j<=m) && bit(mid,j)==1 && bit(mid,j+1)==1)flipped=true;
                    for(int j=5;j<13;j++)if((m!=22 || k-7+j<=m) && bit(rec.near,j)==1 && bit(rec.near,j+1)==1)flipped=true;
                }
                if(!clear||!flipped){
                    residual.Add(new Row(rec.near,mid,rec.q,rec.signature)); if(!clear)unclear.Add(rec.signature);remtags.Add(rec.signature);
                }
            }
        }
        var states=new HashSet<long>();
        foreach(var r in residual){
            bool special=m%3==2 && r.q==0 && ((r.core>>2)&31)==31 &&
                    (bit(r.near,6)==1||bit(r.near,5)==0);
            states.Add(((long)r.signature<<6)+2*(r.q+8)+(special?1:0));
        }
        int paired=0;
        foreach(long left in states)foreach(long right in states){
            if(!compatible((int)(left>>6),(int)(right>>6)))continue;
            paired++;
            if((left&62)!=16||(right&62)!=16||((left|right)&1)==0)
                {
                    int u=(int)((left&62)/2-8),v=(int)((right&62)/2-8);
                    bool central=!unclear.Contains((int)(left>>6))&&!unclear.Contains((int)(right>>6))
                          && ((m%3==1&&u==2&&v==2)||(m%3==2&&u==1&&v==1));
                    bool extendedTail=m%3==2 && ((u==0&&(left&1)==1&&v==1)||
                                                     (v==0&&(right&1)==1&&u==1));
                    if(!central&&!extendedTail)throw new Exception("uncovered paired front");
                }
        }
        int expected=m%3==0?0:m%3==1?5:8;
        if(m==18 || m==21 || m==24 || m==27)expected=2;
        if(m==22 || m==25 || m==28)expected=7;
        if(m==23 || m==26)expected=10;
        if(states.Count!=expected)throw new Exception("unexpected half states");
        if(paired!=((m==23 || m==26)?49:m%3==0?0:m%3==1?4:33))throw new Exception("unexpected paired count");
        return String.Format("m={0}, initial={1}, live types={2}, extended={3}, unresolved half types={4}, compatible pairs guarded={5}",m,bank.Count,live.Count,tested,states.Count,paired);
    }
}
