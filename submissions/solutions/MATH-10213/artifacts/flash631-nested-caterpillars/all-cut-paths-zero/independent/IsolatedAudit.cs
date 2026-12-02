using System;
using System.Collections.Generic;
class IsolatedAudit
{
    const int k=4, m=3*k, n=4*m, c=2*m-1, h=2*k-1, top=3*n;
    static int[] width=new int[n], gap=new int[n], left=new int[n], right=new int[n], tip=new int[n], tag=new int[top+1];
    static bool[] moves=new bool[n-1];
    static int stamp,switched,turned,grafted;
    static bool Bit(int word,int index){return (word&(1<<index))!=0;}
    static int Count(int x){int a=0;while(x!=0){x&=x-1;a++;}return a;}
    static bool Mark(int x){if(x<0||x>top||tag[x]==stamp)return false;tag[x]=stamp;return true;}
    static void Test(int x,int y,bool useTurn)
    {
        if (!useTurn && (Bit(x,c-2)||Bit(y,c-2)))throw new Exception("wrong center");
        if(useTurn && !Bit(x,c-2))throw new Exception("wrong direction");
        // The old isolated word is X-R-reverse(Y), with a one representing L.
        for(int j=0;j<n-1;j++)moves[j]=j<c?Bit(x,j):j>c?Bit(y,n-2-j):false;
        int rows=n;int donor=-1,ww=0,gg=0;
        if(useTurn){
            for(int i=0;i<n;i++){
                if(i<m-1){width[i]=12*m-i;gap[i]=4*m-3-2*i;}
                else if(i==m-1){width[i]=11*m+1;gap[i]=1;}
                else if(i<c-1){width[i]=12*m-1-i;gap[i]=4*m-3-2*i;}
                else if(i==c-1){width[i]=10*m;gap[i]=4*m-1;}
                else if(i==c){width[i]=8*m+2;gap[i]=2*m-1;}
                else {int j=i-c-1;width[i]=8*m+1-j;gap[i]=4*m-2*j;}
            }
        }else{
            for(int i=0;i<n-2;i++)moves[i]=!moves[i<m-1?i:i+1];
            rows=n-1;donor=2*m+1+m-2;
            for(int i=0,j=0;i<n;i++){
                int W,G;
                if(i==0){W=12*m;G=1;}
                else if(i<m){W=12*m-1-i;G=4*m-1-2*i;}
                else if(i==m){W=11*m-1;G=4*m-1;}
                else if(i<2*m){W=12*m-1-i;G=4*m-2*i;}
                else if(i==2*m){W=10*m-1;G=4*m;}
                else if(i==2*m+1){W=8*m;G=2*m;}
                else{int z=i-2*m-1;W=8*m-z-(z>=m?1:0);G=4*m-2*z-(z>=m?1:0);}
                if(i==donor){ww=W;gg=G;continue;}width[j]=W;gap[j]=G;j++;
            }
        }
        stamp++;left[0]=0;right[0]=top;Mark(0);Mark(top);
        for(int i=1;i<rows;i++){
            bool l=moves[i-1];
            left[i]=l?right[i-1]-width[i]:left[i-1];right[i]=left[i]+width[i];
            if(!Mark(l?left[i]:right[i]))throw new Exception("duplicate endpoint");
        }
        int retained=left[m-2];int changes=0;
        if(!useTurn && (!Mark(retained+gg)||!Mark(retained+ww)))throw new Exception("graft collision");
        for(int i=0;i<rows;i++){
            int lo=left[i]+gap[i],hi=right[i]-gap[i];
            if(useTurn){
                if(i==m-1)tip[i]=moves[i]?lo:hi;
                else if(i==c-1)tip[i]=hi;
                else if(i==c)tip[i]=left[i]-gap[i];
                else if(i<c-1)tip[i]=lo<left[c]?lo:hi;
                else tip[i]=lo;
            }else{
                if(i==0)tip[i]=moves[0]?1:top-1;
                else if(i==m||i==2*m||i==2*m+1)tip[i]=hi;
                else if(i<2*m){
                    bool normal=lo<=left[2*m]+2*m-2;
                    bool change=normal && lo==retained+gg;
                    if(change){changes++;if(i!=m-3)throw new Exception("wrong switched row");}
                    tip[i]=normal&&!change?lo:hi;
                }
                else tip[i]=lo;
            }
            if(!Mark(tip[i]))throw new Exception("duplicate private at "+i+" for halves "+x+" "+y);
        }
        if(useTurn)turned++;else{grafted++;switched+=changes;}
    }
    public static void Main(){
      int bound=1<<c, before=(1<<h)-1;
      List<int> crit=new List<int>();
      Dictionary<int,List<int>> extremes=new Dictionary<int,List<int>>();
      for(int x=0;x<bound;x++){
        if(!Bit(x,h-1)||Bit(x,h)||!Bit(x,m-2)||!Bit(x,m-1)||!Bit(x,c-1))continue;
        if(c-h-Count(x>>h)!=2*k)continue;
        crit.Add(x);
        int key=2*Count(x&before)+(Bit(x,c-2)?1:0);
        List<int> b;if(!extremes.TryGetValue(key,out b)){b=new List<int>{x,x};extremes[key]=b;}
        b[1]=x;
      }
      foreach(int x in crit)foreach(List<int> ends in extremes.Values)foreach(int y in ends){
         if(Bit(x,c-2))Test(x,y,true);
         else if(Bit(y,c-2))Test(y,x,true);
         else Test(x,y,false);
      }
      Console.WriteLine("m={0} all critical half words={1}, ordered half-pair tests={2}, turned={3}, fixed donor={4}, switched={5}",m,crit.Count,turned+grafted,turned,grafted,switched);
    }
}
